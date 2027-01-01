namespace Vaults.Handover

-- Ideal keys. Root n + 1 is sealed for each device kept at change n, under
-- that device's own key together with root n. `keys` lists devices whose
-- private key the reader holds. `roots` lists roots the reader already has.
inductive Learns (kept : Nat → List Nat) (keys roots : List Nat) : Nat → Prop where
  | had {n} (h : n ∈ roots) : Learns kept keys roots n
  | handed {n d} (listed : d ∈ kept n) (own : d ∈ keys) (old : Learns kept keys roots n) :
      Learns kept keys roots (n + 1)

variable {kept : Nat → List Nat} {keys roots : List Nat} {n : Nat}

-- A kept device may be away for any number of changes and still catch up.
theorem catchesUp {d : Nat} (own : d ∈ keys) (start : Learns kept keys roots n) (m : Nat)
    (always : ∀ i, n ≤ i → i < n + m → d ∈ kept i) : Learns kept keys roots (n + m) := by
  induction m with
  | zero => exact start
  | succ m ih =>
    exact .handed (always (n + m) (by omega) (by omega)) own
      (ih fun i low high => always i low (by omega))

-- Someone left out of one change never learns that root or any later one,
-- even with every older root and their own device keys.
theorem droppedStaysOut (old : ∀ r ∈ roots, r ≤ n) (out : ∀ d ∈ keys, d ∉ kept n)
    {m : Nat} (later : n < m) : ¬ Learns kept keys roots m := by
  intro known
  induction known with
  | had h => exact absurd (old _ h) (by omega)
  | @handed i d listed own _ ih =>
    by_cases eq : i = n
    · subst eq; exact out d own listed
    · exact ih (by omega)

-- Breaking every device key is not enough without a root to start from.
theorem outsiderLearnsNothing : ¬ Learns kept keys [] n := by
  intro known
  induction known with
  | had h => simp at h
  | handed _ _ _ ih => exact ih

-- Attack that succeeds: a compromised device that the owner keeps.
theorem keptThiefLearns {d : Nat} (own : d ∈ keys) (listed : d ∈ kept n)
    (old : n ∈ roots) : Learns kept keys roots (n + 1) := .handed listed own (.had old)

-- An entry box names one key by a collision-free commitment. Two readers who
-- use different slots of the same box therefore read the same entry.
structure Box (K C B : Type) where
  commitment : C
  sealed : B

def read {K C B E : Type} [DecidableEq C] (commit : K → C) (decrypt : K → B → Option E)
    (box : Box K C B) (key : K) : Option E :=
  if commit key = box.commitment then decrypt key box.sealed else none

theorem oneView {K C B E : Type} [DecidableEq C] {commit : K → C}
    {decrypt : K → B → Option E} (unique : ∀ a b, commit a = commit b → a = b)
    {box : Box K C B} {a b : K} {x y : E}
    (first : read commit decrypt box a = some x) (second : read commit decrypt box b = some y) :
    x = y := by
  unfold read at first second
  split at first <;> split at second <;> try contradiction
  rename_i p q
  have eq := unique a b (p.trans q.symm)
  subst eq
  simpa [first] using second

end Vaults.Handover
