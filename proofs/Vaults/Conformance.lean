import Vaults.RecoveryProtocol
import Vaults.Deletion

namespace Vaults.Conformance
open RecoveryProtocol ClientReplacement ProviderContracts ClientAuthority

structure State where
  vault : Vault
  -- Owner-only ticket bindings store (record ID, security revision).
  targets : Nat → Option (Placement.RecordId × Nat) := fun _ => none

-- Owner actions are privileged. An application can submit only an attempt.
-- The host supplies the measured App and verified request evidence.
inductive Command where
  | put (k : Placement.RecordId) (expected : Option Nat) (value : Placement.Payload) (pool : List Nat)
  | deleteRecord (id : Placement.RecordId) (expected keep : Nat)
  | restoreRecord (src dst : Placement.RecordId) (policy : Nat) (pool : List Nat)
  | manage (action : Change) (e : Evidence)
  | grant (app : App) (key : Placement.RecordId) (a : Runtime.Approval)
  | attempt (app : App) (key : Placement.RecordId) (c : Journal.Context) (interrupted : Bool)
  | recoverDevice (q : Request)
  | tick (now : Int)
  | restart (disk : Journal.Log)

def bound (s : State) (key : Placement.RecordId) (n : Nat) : Bool :=
  match Placement.revision s.vault.index key with
  | none => false
  | some x => decide (s.targets n = some (key,x))

def withHost (s : State) (h : Host) : State := {s with vault := {s.vault with host := h}}

-- Owner time is trusted and advances independently of client commands.
def now (s : State) := max s.vault.host.owner.journal.clock s.vault.host.owner.workspace.release.now

-- Clear all ticket bindings for the affected ID on successful commit.
-- Every other record retains its own target bindings.
def commitRecord (s : State) (k : Placement.RecordId) (candidate : Option Placement.Index) : State :=
  match candidate with
  | none => s
  | some i => {s with
      vault := {s.vault with index := i}
      targets := fun n => (s.targets n).filter fun target => decide (target.1 ≠ k)}

-- A refused mutation has no successor. A denied attempt can still consume
-- a ticket on interruption, so its returned state must always be retained.
def step (s : State) : Command → State × Boundary.Result
  | .put k e v pool =>
    let next := (Placement.put s.vault.index k e v pool).getD s.vault.index
    ({s with vault := {s.vault with index := next}},.deny)
  | .deleteRecord k expected keep =>
    (commitRecord s k (Deletion.remove s.vault.index k expected (now s) keep),.deny)
  | .restoreRecord src dst policy pool =>
    (commitRecord s dst (Deletion.restore s.vault.index src dst (now s) policy pool),.deny)
  | .manage action e =>
    (withHost s ((change s.vault.host action e).getD s.vault.host),.deny)
  | .grant app k a =>
    match Placement.revision s.vault.index k, issue s.vault.host app a with
    | some x, some (h,n) =>
      ({withHost s h with targets := fun i => if i = n then some (k,x) else s.targets i},.deny)
    | _,_ => (s,.deny)
  | .attempt app key c b =>
    if bound s key c.request.op.id then
      let (h,r) := invoke s.vault.host app c b
      (withHost s h,r)
    else (s,.deny)
  | .recoverDevice q =>
    match recover s.vault q with
    | none => (s,.deny)
    | some v => (⟨v,fun _ => none⟩,.deny)
  | .tick time =>
    let h := s.vault.host
    let next := withHost s {h with owner := (Protocol.step h.owner (.tick time)).1}
    ({next with vault := {next.vault with index := Deletion.sweep s.vault.index (now next)}},.deny)
  | .restart disk =>
    let h := s.vault.host
    (withHost s {h with owner := (Protocol.step h.owner (.restart disk)).1},.deny)

def run (s : State) (xs : List Command) := xs.foldl (fun a e => (step a e).1) s

theorem exactTarget (s : State) (k : Placement.RecordId) (app : App) (c : Journal.Context) (b : Bool)
    (ok : (step s (.attempt app k c b)).2 ≠ .deny) :
    (∃ x, Placement.revision s.vault.index k = some x ∧ s.targets c.request.op.id = some (k,x)) ∧
    matchesTicket s.vault.host app c.request.op.id = true ∧
    Protocol.permit s.vault.host.owner c ∧ b = false := by
  by_cases link : bound s k c.request.op.id = true
  · simp only [step, if_pos link] at ok
    obtain ⟨client,valid,done,_⟩ := instruction app c b ok
    refine ⟨?_,client,valid,done⟩
    cases loc : Placement.revision s.vault.index k <;> simp [bound,loc] at link ⊢
    exact link
  · simp [step,link] at ok

-- Even equal payloads, labels and a common requesting client cannot
-- substitute another record for a ticket's designated ID.
theorem noRecordSubstitution (s : State) (a b : Placement.RecordId)
    (different : b ≠ a) (x : Nat) (app : App) (c : Journal.Context) (interrupted : Bool)
    (target : s.targets c.request.op.id = some (a,x)) :
    step s (.attempt app b c interrupted) = (s,.deny) := by
  have no : bound s b c.request.op.id = false := by
    cases loc : Placement.revision s.vault.index b <;>
      simp [bound,loc,target,Ne.symm different]
  simp [step,no]

theorem staleSecurityRevision (s : State) (k : Placement.RecordId) (x n : Nat)
    (target : s.targets n = some (k,x)) (changed : Placement.revision s.vault.index k ≠ some x) :
    bound s k n = false := by
  cases loc : Placement.revision s.vault.index k <;> simp [bound,loc,target] at changed ⊢
  exact Ne.symm changed

-- Monotonicity of all persistent security state over mixed traces.
def Extends (s t : State) : Prop :=
  s.vault.host.owner.journal.log <+: t.vault.host.owner.journal.log ∧
  s.vault.index.used ⊆ t.vault.index.used ∧
  s.vault.host.clients.blockedDevices ⊆ t.vault.host.clients.blockedDevices ∧
  (Placement.Valid s.vault.index → Placement.Valid t.vault.index)

theorem unchanged (s : State) : Extends s s := by simp [Extends]

theorem grows (s : State) (event : Command) : Extends s (step s event).1 := by
  cases event with
  | put k e v pool =>
    cases h : Placement.put s.vault.index k e v pool with
    | none => simpa only [step,h,Option.getD_none,withHost] using unchanged s
    | some i =>
      obtain ⟨x,_,rfl⟩ := Placement.placed h
      simp only [step,h,Option.getD_some]
      refine ⟨List.prefix_rfl, ?_, List.Subset.refl _, fun a => (Placement.consistent a h).1⟩
      exact fun _ hx => List.mem_cons.mpr (.inr hx)
  | deleteRecord k expected keep =>
    cases h : Deletion.remove s.vault.index k expected (now s) keep with
    | none => simpa only [step,h,commitRecord] using unchanged s
    | some i =>
      obtain ⟨_,_,_,_,rfl⟩ := Deletion.removed h
      simp only [step,h,commitRecord]
      exact ⟨List.prefix_rfl,List.Subset.refl _,List.Subset.refl _,fun a => Deletion.stillValid a h⟩
  | restoreRecord src dst policy pool =>
    cases h : Deletion.restore s.vault.index src dst (now s) policy pool with
    | none => simpa only [step,h,commitRecord] using unchanged s
    | some i =>
      obtain ⟨_,_,_,_,_,_,_,wrote,rfl⟩ := Deletion.restored h
      obtain ⟨_,_,rfl⟩ := Placement.placed wrote
      simp only [step,h,commitRecord]
      refine ⟨List.prefix_rfl, ?_, List.Subset.refl _,fun a => (Placement.consistent a wrote).1⟩
      exact fun _ hx => List.mem_cons.mpr (.inr hx)
  | manage action e =>
    cases h : change s.vault.host action e with
    | none => simpa only [step,h,Option.getD_none,withHost] using unchanged s
    | some host =>
      obtain ⟨o,_,ok⟩ := ownerIntact h
      simp [Extends,step,h,withHost,o,(guardChange ok).2.2.2.1]
  | grant app key a =>
    simp only [step]
    split
    · rename_i _ _ _ _ issuedOK
      obtain ⟨log,clients,_⟩ := issued issuedOK
      simp [Extends,withHost,log,clients]
    · exact unchanged s
  | attempt app k c b =>
    by_cases hit : bound s k c.request.op.id = true
    · by_cases ok : matchesTicket s.vault.host app c.request.op.id = true
      · simp only [step,if_pos hit,invoke,if_pos ok]
        exact ⟨Protocol.ledger _ _, List.Subset.refl _, List.Subset.refl _, id⟩
      · simpa [step,hit,invoke,ok,withHost] using unchanged s
    · simpa [step,hit] using unchanged s
  | recoverDevice q =>
    cases h : recover s.vault q with
    | none => simpa only [step,h] using unchanged s
    | some v =>
      simp only [step,h]
      obtain ⟨_,_,rot,eq⟩ := committed h
      refine ⟨?_,?_,?_,fun a => (restored h a).1⟩
      · simp [(continuity h).1]
      · simp [(Placement.rotated rot).2.2.2]
      · rw [eq]
        exact fun _ hx => List.mem_cons.mpr (.inr hx)
  | tick n => exact ⟨Protocol.ledger _ (.tick n),List.Subset.refl _,List.Subset.refl _,id⟩
  | restart d => exact ⟨Protocol.ledger _ (.restart d),List.Subset.refl _,List.Subset.refl _,id⟩

theorem trace (s : State) (events : List Command) : Extends s (run s events) := by
  induction events generalizing s with
  | nil => exact unchanged _
  | cons e es ih =>
    obtain ⟨a,b,c,d⟩ := grows s e
    obtain ⟨w,x,y,z⟩ := ih (step s e).1
    exact ⟨a.trans w,b.trans x,c.trans y,z ∘ d⟩

def retired (s : State) (x : Nat) : Prop :=
  x ∈ s.vault.index.used ∧ x ∉ Placement.slots s.vault.index

theorem remainsRetired (s : State) (x : Nat) (old : retired s x) (e : Command) :
    retired (step s e).1 x := by
  refine ⟨(grows s e).2.1 old.1, ?_⟩
  cases e with
  | deleteRecord k expected keep =>
    cases h : Deletion.remove s.vault.index k expected (now s) keep with
    | none => simp only [step,h,commitRecord]; exact old.2
    | some i =>
      obtain ⟨_,_,_,_,rfl⟩ := Deletion.removed h
      simp only [step,h,commitRecord]
      have sub : (Placement.without s.vault.index.rows k).Sublist s.vault.index.rows :=
        List.filter_sublist
      exact fun m => old.2 ((sub.map Prod.snd).subset m)
  | restoreRecord src dst policy pool =>
    cases h : Deletion.restore s.vault.index src dst (now s) policy pool with
    | none => simp only [step,h,commitRecord]; exact old.2
    | some i =>
      obtain ⟨_,_,_,_,_,_,_,wrote,rfl⟩ := Deletion.restored h
      obtain ⟨y,fresh,rfl⟩ := Placement.placed wrote
      simp only [step,h,commitRecord,Deletion.link,Placement.slots,List.map_cons,List.mem_cons]
      have sub : (Placement.without s.vault.index.rows dst).Sublist s.vault.index.rows :=
        List.filter_sublist
      exact fun hit => hit.elim (fun eq => fresh (eq ▸ old.1))
        (fun m => old.2 ((sub.map Prod.snd).subset m))
  | put k prev val pool =>
    cases h : Placement.put s.vault.index k prev val pool with
    | none => simp only [step,h,Option.getD_none]; exact old.2
    | some idx =>
      obtain ⟨y,fresh,rfl⟩ := Placement.placed h
      simp only [step,h,Option.getD_some,Placement.slots,List.map_cons,List.mem_cons]
      have sub : (Placement.without s.vault.index.rows k).Sublist s.vault.index.rows :=
        List.filter_sublist
      exact fun hit => hit.elim (fun eq => fresh (eq ▸ old.1))
        (fun m => old.2 ((sub.map Prod.snd).subset m))
  | recoverDevice q =>
    cases h : recover s.vault q with
    | none => simp only [step,h]; exact old.2
    | some v =>
      simp only [step,h]
      exact fun m => (Placement.rotated (committed h).2.2.1).2.2.1 x m old.1
  | grant app k a => simp only [step]; split <;> exact old.2
  | attempt app k c b => simp only [step]; split <;> exact old.2
  | _ => exact old.2

theorem neverReactivated (s : State) (x : Nat) (old : retired s x) (xs : List Command) :
    retired (run s xs) x := by
  induction xs generalizing s with
  | nil => exact old
  | cons e es ih => exact ih _ (remainsRetired s x old e)

theorem retiredClient (s : State) (app : App) (gone : s.vault.host.clients.phase app = .retired)
    (e : Command) : (step s e).1.vault.host.clients.phase app = .retired := by
  cases e with
  | deleteRecord _ _ _ | restoreRecord _ _ _ _ =>
    simp only [step,commitRecord]
    split <;> exact gone
  | manage action ev =>
    cases h : change s.vault.host action ev with
    | none => simpa [step,h,withHost] using gone
    | some host =>
      simp only [step,h,Option.getD_some,withHost]
      exact retiredStays (ownerIntact h).2.2 app gone
  | recoverDevice q =>
    cases h : recover s.vault q with
    | none => simpa [step,h] using gone
    | some v =>
      simp only [step,h]
      rw [(committed h).2.2.2]
      simp [install,reset,gone]
  | grant app k a =>
    simp only [step]
    split
    · rename_i _ _ _ _ h
      simpa only [withHost,(issued h).2.1] using gone
    · exact gone
  | attempt app k c b =>
    simp only [step,invoke]
    split
    · split <;> exact gone
    · exact gone
  | _ => exact gone

theorem noReturn (s : State) (app : App) (gone : s.vault.host.clients.phase app = .retired)
    (xs : List Command) : (run s xs).vault.host.clients.phase app = .retired := by
  induction xs generalizing s with
  | nil => exact gone
  | cons e es ih => exact ih _ (retiredClient s app gone e)

theorem permanentBlock (s : State) (q : Request) (v : Vault) (ok : recover s.vault q = some v)
    (xs : List Command) (app : App) (lost : app.device = q.plan.lost)
    (key : Placement.RecordId) (c : Journal.Context) (b : Bool) :
    let later := run (step s (.recoverDevice q)).1 xs
    (step later (.attempt app key c b)).2 = .deny := by
  let first := (step s (.recoverDevice q)).1
  have blocked : app.device ∈ first.vault.host.clients.blockedDevices := by
    simp only [first,step,ok,lost]
    exact (noOldClient ok app 0).2.2
  have kept := (trace first xs).2.2.1 blocked
  have no : matchesTicket (run first xs).vault.host app c.request.op.id = false := by
    simp [matchesTicket,live,kept]
  change (step (run first xs) _).2 = _
  simp [step,invoke,no]
  split <;> rfl

theorem spentForever (s : State) (xs : List Command) (app : App)
    (key : Placement.RecordId) (c : Journal.Context) (b : Bool)
    (spent : c.request.op.id ∈ Journal.spent s.vault.host.owner.journal.log) :
    (step (run s xs) (.attempt app key c b)).2 = .deny := by
  have keep := (trace s xs).1
  have later : c.request.op.id ∈ Journal.spent (run s xs).vault.host.owner.journal.log := by
    obtain ⟨r,m,eq⟩ := List.mem_map.mp spent
    exact List.mem_map.mpr ⟨r,keep.mem m,eq⟩
  apply Classical.byContradiction
  intro ok
  have permit := (exactTarget _ _ _ _ _ ok).2.2.1
  exact Journal.freshTicket permit.2.2 later

end Vaults.Conformance
