import Vaults.Admission
import Vaults.Journal

namespace Vaults.Lifecycle
open Runtime Workspaces

-- One authoritative workspace. An owner supplies an authenticated target
-- suite allowlist and an independent checkpoint. The journal survives rekey.
structure Owner where
  journal : Journal.Anchor
  workspace : Workspace
  history : List Id
  suite : Id
  pqOnly : Bool
  pqSuites : List Id
  nextChallenge : Nat

def linked (o : Owner) (p : Admission.Policy) : Prop :=
  p.expected.domain = o.journal.domain ∧ p.expected.locker = o.journal.locker ∧
  p.expected.history = o.history ∧ p.expected.purpose = .recover ∧
  p.expected.serial = o.nextChallenge ∧ p.expected.suite = o.suite ∧
  p.pqSuites = o.pqSuites ∧ p.requirePQ = o.pqOnly ∧ o.journal.clock ≤ (p.now : Int) ∧
  (p.now : Int) = o.workspace.release.now ∧ Release.current o.workspace.release ∧
  o.workspace.locker.revision < Counters.limit

instance (o : Owner) (p : Admission.Policy) : Decidable (linked o p) := by
  unfold linked
  infer_instance

-- Recovery invalidates all approvals. A successful recovery permits the
-- named device to proceed to enrollment, never to inherit a pending grant.
def recover (o : Owner) (p : Admission.Policy) (r : Admission.Report)
    (vs : List Admission.Vote) : Owner × Option Id :=
  if linked o p ∧ (Admission.authorize p r vs).2 ≠ none then
    let w := o.workspace
    let l := w.locker
    ({o with
      journal := {o.journal with clock := p.now}, nextChallenge := o.nextChallenge + 1,
      workspace := {w with locker := {l with revision := l.revision + 1, pending := []}}},
      some p.expected.device)
  else (o, none)

variable (o : Owner) (p : Admission.Policy) (r : Admission.Report) (vs : List Admission.Vote)

theorem recoveryGuard (ok : (recover o p r vs).2 ≠ none) :
    linked o p ∧ Admission.allowed p r vs ∧ p.pinned = some o.history ∧
    (recover o p r vs).2 = some p.expected.device := by
  unfold recover at *
  split at ok
  · rename_i h
    simp only [if_pos h]
    have valid := (Admission.exactAdmission p r vs h.2).1
    exact ⟨h.1, valid, valid.2.2.1.trans (congrArg some h.1.2.2.1), trivial⟩
  · contradiction

theorem recoveryBarrier (ok : (recover o p r vs).2 ≠ none) :
    let next := (recover o p r vs).1
    next.journal.log = o.journal.log ∧ next.workspace.locker.pending = [] ∧
    next.workspace.locker.revision = o.workspace.locker.revision + 1 ∧
    next.workspace.locker.revoked = o.workspace.locker.revoked ∧
    next.nextChallenge = o.nextChallenge + 1 := by
  unfold recover at *
  split at ok
  · rename_i h
    simp only [if_pos h]
    exact ⟨trivial,trivial,trivial,trivial,trivial⟩
  · contradiction

theorem recoveryOnce (ok : (recover o p r vs).2 ≠ none)
    (r' : Admission.Report) (vs' : List Admission.Vote) :
    (recover (recover o p r vs).1 p r' vs').2 = none := by
  have old := (recoveryGuard o p r vs ok).1.2.2.2.2.1
  have newer := (recoveryBarrier o p r vs ok).2.2.2.2
  have block : ¬ linked (recover o p r vs).1 p := by
    intro h
    have same := h.2.2.2.2.1
    omega
  rw [recover, if_neg (fun h => block h.1)]

-- Suite migration follows successful re-encryption and key replacement.
-- The operation is restricted to owner-authorized targets, never negotiated
-- by storage. Generations advance together, avoiding a partial cutover.
def migrate (o : Owner) (target : Id) (verified : List Id) (staged : Bool) : Owner × Bool :=
  let l := o.workspace.locker
  if staged = true ∧ target ∈ verified ∧ target ≠ o.suite ∧
      (o.pqOnly = true → target ∈ o.pqSuites) ∧
      l.revision < Counters.limit ∧ l.wrapVersion < Counters.limit ∧
      l.dataVersion < Counters.limit ∧ l.signingVersion < Counters.limit then
    let next := {l with
      revision := l.revision + 1, wrapVersion := l.wrapVersion + 1,
      signingVersion := l.signingVersion + 1, dataVersion := l.dataVersion + 1, pending := []}
    ({o with suite := target, workspace := {o.workspace with locker := next}}, true)
  else (o, false)

theorem pqFloor (target : Id) (verified : List Id) (b : Bool)
    (floor : o.pqOnly = true) (weak : target ∉ o.pqSuites) :
    migrate o target verified b = (o, false) := by simp [migrate, floor, weak]

theorem atomicSwitch (target : Id) (verified : List Id) (b : Bool)
    (ok : (migrate o target verified b).2 = true) :
    let next := (migrate o target verified b).1
    let l := next.workspace.locker
    b = true ∧ target ∈ verified ∧ next.suite = target ∧ next.journal = o.journal ∧
    l.pending = [] ∧ l.revision = o.workspace.locker.revision + 1 ∧
    l.dataVersion = o.workspace.locker.dataVersion + 1 ∧
    l.wrapVersion = o.workspace.locker.wrapVersion + 1 ∧
    l.signingVersion = o.workspace.locker.signingVersion + 1 := by
  simp only [migrate] at *
  split at ok
  · rename_i h
    simp only [if_pos h]
    exact ⟨h.1, h.2.1, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  · contradiction

theorem noPartialSwitch (target : Id) (verified : List Id) (b : Bool)
    (bad : (migrate o target verified b).2 = false) :
    (migrate o target verified b).1 = o := by
  simp only [migrate] at *
  split <;> simp_all

end Vaults.Lifecycle
