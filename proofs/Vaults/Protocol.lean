import Vaults.Lifecycle

namespace Vaults.Protocol
open Lifecycle Runtime

-- The host supplies authenticated policy and evidence. Rebuild the live
-- state at commit even if the approval was made against an earlier snapshot.
def bind (o : Owner) (c : Journal.Context) : Journal.Context :=
  {c with portfolio := fun _ => o.workspace, history := o.history}

def permit (o : Owner) (c : Journal.Context) : Prop :=
  (c.config c.request.domain).suite = o.suite ∧
  (o.pqOnly = true → o.suite ∈ o.pqSuites) ∧ Journal.ready o.journal (bind o c)

instance (o : Owner) (c : Journal.Context) : Decidable (permit o c) := by
  unfold permit
  infer_instance

inductive Event where
  | issue (a : Approval)
  | cancel (ticket : Id)
  | revoke (subject : Id)
  | attempt (c : Journal.Context) (interrupted : Bool)
  | recover (p : Admission.Policy) (r : Admission.Report) (vs : List Admission.Vote)
  | migrate (suite : Id) (verified : List Id) (staged : Bool)
  | restart (disk : Journal.Log)
  | tick (now : Int)

def step (o : Owner) : Event → Owner × Boundary.Result
  | .issue a =>
    let w := o.workspace
    let l := (Runtime.issue w.locker w.release.now.toNat a).1
    ({o with workspace := {w with locker := l}}, .deny)
  | .cancel ticket =>
    let w := o.workspace
    ({o with workspace := {w with locker := Runtime.cancel w.locker ticket}}, .deny)
  | .revoke subject =>
    let w := o.workspace
    ({o with workspace := {w with locker := change w.locker (.revoke subject)}}, .deny)
  | .attempt c b =>
    if permit o c then
      let x := bind o c
      let (a, r) := Journal.step o.journal (.attempt x b)
      let w := (Journal.executeRequest x).1 c.request.domain
      ({o with journal := a, workspace := w}, r)
    else (o, .deny)
  | .recover p r vs => ((recover o p r vs).1, .deny)
  | .migrate s v b => ((migrate o s v b).1, .deny)
  | .restart disk => ({o with journal := (Journal.step o.journal (.restart disk)).1}, .deny)
  | .tick t =>
    let a := (Journal.step o.journal (.tick t)).1
    let live := o.workspace.release
    let w := {o.workspace with release := {live with now := max live.now a.clock}}
    ({o with journal := a, workspace := w}, .deny)

theorem commit (o : Owner) (c : Journal.Context) (b : Bool)
    (ok : (step o (.attempt c b)).2 ≠ .deny) :
    permit o c ∧ b = false ∧
    (step o (.attempt c b)).1.workspace.locker.pending.lookup c.request.op.id = none := by
  by_cases h : permit o c
  · simp only [step, if_pos h] at ok ⊢
    have used := Journal.admission _ _ _ ok
    have valid := Composition.endToEnd _ _ _ _ _ _ (Journal.instruction used.1)
    exact ⟨h, used.2.1, valid.2.2.2.2.2⟩
  · simp [step,h] at ok

theorem emptyDenies (o : Owner) (c : Journal.Context) (b : Bool)
    (empty : o.workspace.locker.pending = []) : step o (.attempt c b) = (o, .deny) := by
  have no : ¬ permit o c := by
    intro h
    have valid := Composition.endToEnd _ _ _ _ _ _ (Journal.instruction h.2.2)
    obtain ⟨_, _, found, _⟩ := valid.2.2.2.2.1
    simp [bind, empty] at found
  simp [step, no]

theorem recoveryStopsUse (o : Owner) (p : Admission.Policy) (r : Admission.Report)
    (vs : List Admission.Vote) (c : Journal.Context) (b : Bool)
    (ok : (recover o p r vs).2 ≠ none) :
    let next := (recover o p r vs).1
    step next (.attempt c b) = (next, .deny) :=
  emptyDenies _ _ _ (recoveryBarrier _ _ _ _ ok).2.1

def run (o : Owner) (es : List Event) := es.foldl (fun s e => (step s e).1) o

theorem ledger (o : Owner) (e : Event) :
    o.journal.log <+: (step o e).1.journal.log := by
  cases e with
  | issue _ | cancel _ | revoke _ => simp [step]
  | attempt c b =>
    by_cases h : permit o c
    · simp only [step, if_pos h]
      exact (Journal.monotone _ _).2
    · simp [step,h]
  | recover p r vs =>
    simp only [step, recover]
    split <;> simp
  | migrate s v b =>
    simp only [step, migrate]
    split <;> simp
  | restart disk => exact (Journal.monotone o.journal (.restart disk)).2
  | tick t => exact (Journal.monotone o.journal (.tick t)).2

theorem history (o : Owner) (es : List Event) : o.journal.log <+: (run o es).journal.log := by
  induction es generalizing o with
  | nil => simp [run]
  | cons e es ih => exact (ledger o e).trans (ih (step o e).1)

theorem noReplay (o : Owner) (c d : Journal.Context) (b b' : Bool) (es : List Event)
    (committed : permit o c) (same : d.request.op.id = c.request.op.id) :
    let later := run (step o (.attempt c b)).1 es
    step later (.attempt d b') = (later, .deny) := by
  let first := (step o (.attempt c b)).1
  have recorded : Journal.receipt (bind o c) ∈ first.journal.log := by
    simp [first, step, committed, Journal.step, committed.2.2]
  have kept := (history first es).mem recorded
  have used : d.request.op.id ∈ Journal.spent (run first es).journal.log :=
    List.mem_map.mpr ⟨_, kept, same.symm⟩
  have no : ¬ permit (run first es) d := fun h => Journal.freshTicket h.2.2 used
  exact if_neg no

end Vaults.Protocol
