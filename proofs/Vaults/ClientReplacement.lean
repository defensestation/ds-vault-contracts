import Vaults.ClientAuthority

namespace Vaults.ClientReplacement
open ClientAuthority ProviderContracts Lifecycle

-- Bind each ticket to a measured installation and one activation. The
-- authenticated caller inside the existing locker grant is a separate check.
structure Host where
  owner : Owner
  clients : Registry
  tickets : Nat → Option (App × Nat) := fun _ => none

def scope (o : Owner) : Scope := ⟨o.journal.domain,o.journal.locker⟩

def change (h : Host) (action : Change) (e : Evidence) : Option Host :=
  if h.clients.scope = scope h.owner then
    (applyChange h.clients action e).map fun r => {h with clients := r}
  else none

def issue (h : Host) (app : App) (a : Runtime.Approval) : Option (Host × Nat) := do
  guard (h.clients.scope = scope h.owner)
  let g ← live h.clients app
  let w := h.owner.workspace
  guard (w.locker.nextId < Counters.limit)
  let (l, id) := Runtime.issue w.locker w.release.now.toNat a
  let n ← id
  let next := {h.owner with workspace := {w with locker := l}}
  return ({h with
    owner := next
    tickets := fun i => if i = n then some (app,g) else h.tickets i}, n)

def matchesTicket (h : Host) (app : App) (id : Nat) : Bool :=
  decide (h.clients.scope = scope h.owner) &&
  match live h.clients app with
  | none => false
  | some g => decide (h.tickets id = some (app,g))

def invoke (h : Host) (app : App) (c : Journal.Context) (interrupted : Bool) :
    Host × Boundary.Result :=
  if matchesTicket h app c.request.op.id then
    let (o,r) := Protocol.step h.owner (.attempt c interrupted)
    ({h with owner := o}, r)
  else (h,.deny)

variable {h t : Host} {old next : App} {e : Evidence} {action : Change}

theorem issued {app : App} {a : Runtime.Approval} {n : Nat}
    (ok : issue h app a = some (t,n)) :
    t.owner.journal = h.owner.journal ∧ t.clients = h.clients ∧
    matchesTicket t app n = true := by
  by_cases scopedOK : h.clients.scope = scope h.owner
  · by_cases room : h.owner.workspace.locker.nextId < Counters.limit
    · cases active : live h.clients app with
      | none => simp [issue,guard,scopedOK,active] at ok
      | some g =>
        cases pair : Runtime.issue h.owner.workspace.locker h.owner.workspace.release.now.toNat a with
        | mk l id =>
          cases id with
          | none => simp [issue,guard,scopedOK,room,active,pair] at ok
          | some num =>
            simp [issue,guard,scopedOK,room,active,pair] at ok
            obtain ⟨rfl,rfl⟩ := ok
            simp [matchesTicket,active,scopedOK,scope] at *
    · cases active : live h.clients app <;> simp [issue,guard,scopedOK,room,active,failure] at ok
  · simp [issue,guard,scopedOK,failure] at ok

theorem ownerIntact (ok : change h action e = some t) :
    t.owner = h.owner ∧ t.tickets = h.tickets ∧
    applyChange h.clients action e = some t.clients := by
  unfold change at ok
  split at ok
  · obtain ⟨_,step,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨rfl,rfl,step⟩
  · contradiction

theorem cutover (ok : change h (.replace old next) e = some t) :
    t.clients.phase old = .retired ∧ t.clients.phase next = .approved ∧
    ∀ other, other ≠ old → other ≠ next → t.clients.phase other = h.clients.phase other := by
  have rule := (guardChange (ownerIntact ok).2.2).2.2.2.2
  simp only [transition] at rule
  split at rule
  · rename_i pre
    rw [← Option.some.inj rule]
    simp [setPhase, pre.1]
    grind
  · contradiction

theorem unrelated (ok : change h (.replace old next) e = some t)
    (other : App) (a : other ≠ old) (b : other ≠ next) (n : Nat) :
    matchesTicket t other n = matchesTicket h other n := by
  obtain ⟨owner,tickets,step⟩ := ownerIntact ok
  obtain ⟨_,_,same,blocks,_⟩ := guardChange step
  simp [matchesTicket,owner,tickets,same,live,blocks,(cutover ok).2.2 other a b]

theorem noInheritance (ok : change h (.replace old next) e = some t) (n : Nat) :
    matchesTicket t old n = false ∧ matchesTicket t next n = false := by
  obtain ⟨gone,pending,_⟩ := cutover ok
  simp [matchesTicket,live,gone,pending]

theorem wrongInstallation (n gen : Nat) (ticket : h.tickets n = some (old,gen))
    (different : next ≠ old) : matchesTicket h next n = false := by
  cases state : live h.clients next <;> simp [matchesTicket,state,ticket,Ne.symm different]

theorem staleActivation (app : App) (n g g' : Nat) (ticket : h.tickets n = some (app,g))
    (active : live h.clients app = some g') (diff : g ≠ g') :
    matchesTicket h app n = false := by simp [matchesTicket,active,ticket,diff]

theorem instruction (app : App) (c : Journal.Context) (b : Bool)
    (ok : (invoke h app c b).2 ≠ .deny) :
    matchesTicket h app c.request.op.id = true ∧ Protocol.permit h.owner c ∧ b = false ∧
    (invoke h app c b).1.owner.workspace.locker.pending.lookup c.request.op.id = none := by
  by_cases grant : matchesTicket h app c.request.op.id = true
  · simp only [invoke,if_pos grant] at ok ⊢
    exact ⟨grant,Protocol.commit _ _ _ ok⟩
  · simp [invoke,grant] at ok

end Vaults.ClientReplacement
