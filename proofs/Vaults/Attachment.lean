namespace Vaults.Attachment

-- A file is padded with zeros and cut into pieces of one size.
def pieces (size : Nat) (xs : List Nat) : Nat → List (List Nat)
  | 0 => []
  | n + 1 => xs.take size :: pieces size (xs.drop size) n

def padded (size n : Nat) (file : List Nat) : List Nat :=
  file ++ List.replicate (size * n - file.length) 0

theorem joined (size : Nat) (xs : List Nat) (n : Nat) :
    (pieces size xs n).flatten = xs.take (size * n) := by
  induction n generalizing xs with
  | zero => simp [pieces]
  | succ n ih =>
    rw [pieces, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm, List.take_add]

-- Joining the pieces and cutting to the recorded length returns the file.
theorem fileReturns {size n : Nat} {file : List Nat} (fits : file.length ≤ size * n) :
    ((pieces size (padded size n file) n).flatten).take file.length = file := by
  rw [joined, List.take_take, Nat.min_eq_left fits, padded, List.take_left]

theorem allFull (size n : Nat) (xs : List Nat) (long : size * n ≤ xs.length) :
    (pieces size xs n).map List.length = List.replicate n size := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at long
    simp only [pieces, List.map_cons, List.replicate_succ, List.length_take]
    rw [ih _ (by rw [List.length_drop]; omega), Nat.min_eq_left (by omega)]

-- Storage sees equal pieces. Files that need the same number look alike.
theorem sameView {size n : Nat} {a b : List Nat} (fitsA : a.length ≤ size * n)
    (fitsB : b.length ≤ size * n) :
    (pieces size (padded size n a) n).map List.length =
      (pieces size (padded size n b) n).map List.length := by
  rw [allFull _ _ _ (by simp [padded]; omega), allFull _ _ _ (by simp [padded]; omega)]

-- The number of pieces is rounded up, keeping its three leading binary digits.
def step (n : Nat) : Nat := 2 ^ (Nat.log2 n - 2)
def rounded (n : Nat) : Nat := (n + step n - 1) / step n * step n

theorem stepPositive (n : Nat) : 0 < step n := Nat.pow_pos (by decide)

theorem enough (n : Nat) : n ≤ rounded n := by
  have pos := stepPositive n
  have split := Nat.div_add_mod (n + step n - 1) (step n)
  have small := Nat.mod_lt (n + step n - 1) pos
  rw [Nat.mul_comm] at split
  unfold rounded
  omega

-- Rounding never adds more than a quarter.
theorem fewExtra (n : Nat) : 4 * rounded n ≤ 5 * n := by
  have pos := stepPositive n
  have low : rounded n ≤ n + step n - 1 := Nat.div_mul_le_self _ _
  by_cases small : Nat.log2 n < 2
  · have one : step n = 1 := by unfold step; rw [Nat.sub_eq_zero_of_le (by omega)]
    omega
  · have nonzero : n ≠ 0 := by rintro rfl; simp at small
    have power : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le nonzero
    have four : 4 * step n = 2 ^ Nat.log2 n := by
      unfold step
      rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_add]
      congr 1
      omega
    omega

-- The item lists the digest of every piece in order. With no collisions, a
-- reader accepts only those pieces: none missing, added, swapped or changed.
def accepts {B D : Type} [DecidableEq D] (digest : B → D) (listed : List D) (found : List B) : Bool :=
  found.map digest = listed

theorem exactPieces {B D : Type} [DecidableEq D] {digest : B → D}
    (unique : ∀ a b, digest a = digest b → a = b) {sent found : List B}
    (ok : accepts digest (sent.map digest) found = true) : found = sent := by
  simp only [accepts, decide_eq_true_eq] at ok
  induction found generalizing sent with
  | nil => cases sent <;> simp_all
  | cons x xs ih =>
    cases sent with
    | nil => simp at ok
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at ok
      rw [unique _ _ ok.1, ih ok.2]

-- Clean-up deletes only boxes this device knows were replaced and that no
-- version it must keep still uses.
def clean (store replaced kept : List Nat) : List Nat :=
  store.filter fun d => !(replaced.contains d && !kept.contains d)

theorem unknownStays {store replaced kept : List Nat} {d : Nat} (here : d ∈ store)
    (unknown : d ∉ replaced) : d ∈ clean store replaced kept := by
  simp [clean, here, unknown]

theorem usedStays {store replaced kept : List Nat} {d : Nat} (here : d ∈ store)
    (used : d ∈ kept) : d ∈ clean store replaced kept := by
  simp [clean, here, used]

-- Mistake that loses data: deleting everything this device can't account for
-- removes the boxes of a locker whose extra lock is closed.
theorem carelessLoses {store kept : List Nat} {d : Nat} (closed : d ∉ kept) :
    d ∉ store.filter (fun x => kept.contains x) := by simp [closed]

example : [1, 4, 7, 8, 9, 17, 33, 65, 96].map rounded = [1, 4, 7, 8, 10, 20, 40, 80, 96] := by decide

end Vaults.Attachment
