/-!
Where the register and the stores are ("Places" in the format). A device
compares each list with the last one it accepted. `used` holds the IDs that
the owner record names now, so changing it needs its own approvals.
-/
namespace Vaults.Places

abbrev List' := Nat → Option Nat   -- from an ID to its role, type and address

def Accept (before after : List') (used : List Nat) : Prop :=
  ∀ id a, before id = some a → (∀ b, after id = some b → b = a) ∧ (id ∈ used → after id ≠ none)

/-- An ordinary save can't send anyone to another address for a store in use. -/
theorem fixedWhileUsed {before after : List'} {used : List Nat} {id a : Nat}
    (ok : Accept before after used) (listed : before id = some a) (inUse : id ∈ used) :
    after id = some a := by
  obtain ⟨same, kept⟩ := ok id a listed
  cases h : after id with
  | none => exact absurd h (kept inUse)
  | some b => rw [same b h]

inductive Run (used : List Nat) : List' → List' → Prop
  | here (p : List') : Run used p p
  | next {p q r : List'} (path : Run used p q) (ok : Accept q r used) : Run used p r

/-- The same holds over any number of saves, for as long as it is in use. -/
theorem fixedOverRun {used : List Nat} {p q : List'} {id a : Nat} (run : Run used p q)
    (listed : p id = some a) (inUse : id ∈ used) : q id = some a := by
  induction run with
  | here => exact listed
  | next _ ok ih => exact fixedWhileUsed ok ih inUse

/-- A store that is no longer in use may leave the list. -/
theorem unusedMayGo (p : List') (id : Nat) (used : List Nat) (free : id ∉ used) :
    Accept p (fun x => if x = id then none else p x) used := by
  intro x a h
  by_cases e : x = id
  · subst e; simp [free]
  · simp [e, h]

/-- The limit: an ID that left the list and came back can have a new address,
so using it again needs the approval for changing stores. -/
theorem returnedMayDiffer : ∃ p q r : List', Accept p q [] ∧ Accept q r [] ∧ p 0 = some 1 ∧ r 0 = some 2 :=
  ⟨fun _ => some 1, fun _ => none, fun _ => some 2, by simp [Accept], by simp [Accept], rfl, rfl⟩

end Vaults.Places
