import Vaults.Runtime

namespace Vaults.LockerIdentity
open Runtime

-- Entropy is external. A collision, a retired name or zero cannot be issued.
-- One batch may have to allocate several addresses before publishing any.
def choose (used pool : List Id) : Option Id :=
  pool.find? fun x => decide (x ≠ 0 ∧ x ∉ used)

theorem fresh {used pool : List Id} {x : Id} (h : choose used pool = some x) :
    x ≠ 0 ∧ x ∉ used := by
  unfold choose at h
  exact of_decide_eq_true (List.find?_some (p := fun n => decide (n ≠ 0 ∧ n ∉ used)) h)

theorem exhausted (used pool : List Id) (blocked : ∀ x ∈ pool, x = 0 ∨ x ∈ used) :
    choose used pool = none := by
  apply List.find?_eq_none.mpr
  intro x hx
  simp only [decide_eq_true_eq]
  exact fun h => (blocked x hx).elim h.1 h.2

-- Allocate in index order. Each step reserves a name
-- using fresh candidates, or rejects the entire batch.
def allocate (used : List Id) : List (List Id) → Option (List Id)
  | [] => some []
  | pool :: rest => do
    let x ← choose used pool
    let xs ← allocate (x :: used) rest
    return x :: xs

theorem batch {used : List Id} {pools : List (List Id)} {ids : List Id}
    (ok : allocate used pools = some ids) :
    ids.length = pools.length ∧ ids.Nodup ∧ ∀ x ∈ ids, x ≠ 0 ∧ x ∉ used := by
  induction pools generalizing used ids with
  | nil => simp [allocate] at ok; simp [ok]
  | cons p ps ih =>
    cases picked : choose used p with
    | none => simp [allocate,picked] at ok
    | some x =>
      cases tail : allocate (x :: used) ps with
      | none => simp [allocate,picked,tail] at ok
      | some xs =>
        simp [allocate,picked,tail] at ok
        subst ids
        obtain ⟨len, nd, rest⟩ := ih tail
        have free := fresh picked
        simp only [List.length_cons, len, List.nodup_cons, List.mem_cons] at *
        grind

end Vaults.LockerIdentity
