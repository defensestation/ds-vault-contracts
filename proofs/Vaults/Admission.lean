import Vaults.Workspaces
import Vaults.Counters

namespace Vaults.Admission
open Workspaces Runtime

inductive Task where
  | enroll
  | recover
deriving DecidableEq

-- Exact equality represents a domain-separated digest of the canonical
-- descriptor. Assignment order is the authenticated trustee order.
structure DealingRef where
  domain : Domain
  locker : Id
  version : Nat
  modulus : Nat
  assignments : List (Id × Nat)
  commitment : Nat
deriving DecidableEq

-- Domain includes the pinned root. The checkpoint is the independently
-- witnessed history, not a value learned from the recovery package alone.
-- Trustees also approve the device to block. Zero names none, as for enrollment.
structure Challenge where
  domain : Domain
  locker : Id
  purpose : Task
  device : Id
  measurement : Id
  suite : Id
  history : List Id
  serial : Nat
  deadline : Nat
  lost : Id
  dealing : Option DealingRef
deriving DecidableEq

structure Policy where
  expected : Challenge
  trustees : List Id
  threshold : Nat
  now : Nat
  pinned : Option (List Id)
  requireHardware : Bool
  requirePQ : Bool
  pqSuites : List Id
  -- Owner state, independent of the supplied package. None for device-only use.
  currentDealing : Option DealingRef

-- Only a verifier can produce authenticated statements in this model.
structure Vote where
  signer : Id
  statement : Challenge
  valid : Bool

structure Report where
  statement : Challenge
  verified : Bool
  hardware : Bool
  nonexportable : Bool

def distinct : List Id → List Id
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

theorem distinctMembers (x : Id) (xs : List Id) : x ∈ distinct xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons y ys ih =>
    simp only [distinct]
    split <;> simp only [List.mem_cons, ih] <;> grind

theorem countedOnce (xs : List Id) : (distinct xs).Nodup := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    simp only [distinct]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨mt (distinctMembers x xs).mp h, ih⟩

def voters (p : Policy) (vs : List Vote) : List Id :=
  distinct ((vs.filter fun v => decide (v.valid = true ∧ v.signer ∈ p.trustees ∧
    v.statement = p.expected)).map Vote.signer)

theorem genuineVote (p : Policy) (vs : List Vote) (x : Id) :
    x ∈ voters p vs ↔ ∃ v ∈ vs, (v.valid = true ∧ v.signer ∈ p.trustees ∧
      v.statement = p.expected) ∧ v.signer = x := by
  simp [voters, distinctMembers, List.mem_map, and_assoc]

abbrev validTarget (c : Challenge) : Prop :=
  c.device ≠ 0 ∧
  (c.purpose = .recover → c.lost ≠ 0 ∧ c.lost ≠ c.device) ∧
  (c.purpose = .enroll → c.lost = 0 ∧ c.dealing = none)

def allowed (p : Policy) (r : Report) (vs : List Vote) : Prop :=
  p.expected.serial < Counters.limit ∧ p.now < p.expected.deadline ∧
  p.pinned = some p.expected.history ∧ r.statement = p.expected ∧ r.verified = true ∧
  (p.requireHardware = true → r.hardware = true ∧ r.nonexportable = true) ∧
  (p.requirePQ = true → p.expected.suite ∈ p.pqSuites) ∧
  validTarget p.expected ∧ p.expected.dealing = p.currentDealing ∧
  0 < p.threshold ∧ p.threshold ≤ (voters p vs).length

instance (p : Policy) (r : Report) (vs : List Vote) : Decidable (allowed p r vs) := by
  unfold allowed
  infer_instance

-- Success authorizes only the named task. It consumes the challenge.
def authorize (p : Policy) (r : Report) (vs : List Vote) : Policy × Option Challenge :=
  if allowed p r vs then
    ({p with expected := {p.expected with serial := p.expected.serial + 1}}, some p.expected)
  else (p, none)

variable (p : Policy) (r : Report) (vs : List Vote)

theorem exactAdmission (ok : (authorize p r vs).2 ≠ none) :
    allowed p r vs ∧ (authorize p r vs).2 = some p.expected := by
  unfold authorize at *
  split <;> simp_all

theorem quorum (ok : (authorize p r vs).2 ≠ none) :
    0 < p.threshold ∧ p.threshold ≤ (voters p vs).length ∧ (voters p vs).Nodup := by
  obtain ⟨_, _, _, _, _, _, _, _, _, pos, bound⟩ := (exactAdmission p r vs ok).1
  exact ⟨pos, bound, countedOnce _⟩

theorem targetBound (ok : allowed p r vs) :
    validTarget p.expected ∧ p.expected.dealing = p.currentDealing := by
  obtain ⟨_, _, _, _, _, _, _, valid, pin, _⟩ := ok
  exact ⟨valid, pin⟩

theorem noWitness (lost : p.pinned = none) : authorize p r vs = (p, none) := by
  simp [authorize, allowed, lost]

theorem noDowngrade (pq : p.requirePQ = true) (bad : p.expected.suite ∉ p.pqSuites) :
    authorize p r vs = (p, none) := by
  simp [authorize, allowed, pq, bad]

theorem noReportReplay (ok : (authorize p r vs).2 ≠ none) (other : List Vote) :
    (authorize (authorize p r vs).1 r other).2 = none := by
  obtain ⟨valid, _⟩ := exactAdmission p r vs ok
  have eq := valid.2.2.2.1
  let next := {p.expected with serial := p.expected.serial + 1}
  have mismatch : r.statement ≠ next := by
    intro same
    have bad := congrArg Challenge.serial (eq.symm.trans same)
    simp [next] at bad
  have no : ¬ allowed (authorize p r vs).1 r other := by
    intro h
    apply mismatch
    have same := h.2.2.2.1
    simpa only [authorize, if_pos valid] using same
  rw [authorize, if_neg no]

end Vaults.Admission
