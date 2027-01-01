/-!
A host that makes a web request for a service ("services" in the format). The
service never sees the secret that goes along.
-/
namespace Vaults.Requests

/-! Which requests may go out. -/
inductive Way | now | ask
deriving DecidableEq

structure Request where
  method : Nat
  host : Nat
  path : List Nat
deriving DecidableEq

structure Row where
  request : Request
  below : Bool          -- the path ends with a slash, so everything under it counts
  way : Way
deriving DecidableEq

def covers (r : Row) (q : Request) : Bool :=
  r.request.method == q.method && r.request.host == q.host &&
    (if r.below then r.request.path.isPrefixOf q.path else r.request.path == q.path)

inductive Verdict | send | ask | denied
deriving DecidableEq

-- `sites` are the websites of the item.
def judge (sites : List Nat) (rows : List Row) (q : Request) : Verdict :=
  let mine := rows.filter (covers · q)
  if !sites.contains q.host || mine.isEmpty then .denied
  else if mine.any (·.way == .ask) then .ask else .send

/-- A secret goes only to a website that its item names, and only for a request
that the owner listed. -/
theorem onlyListed {sites : List Nat} {rows : List Row} {q : Request} (h : judge sites rows q ≠ .denied) :
    q.host ∈ sites ∧ ∃ r ∈ rows, covers r q = true := by
  unfold judge at h
  simp only at h
  split at h
  · exact absurd rfl h
  · next c =>
    simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, List.isEmpty_iff] at c
    refine ⟨by simpa using c.1, ?_⟩
    cases e : rows.filter (covers · q) with
    | nil => exact absurd e c.2
    | cons r rs =>
      have m : r ∈ rows.filter (covers · q) := by simp [e]
      exact ⟨r, List.mem_filter.mp m⟩

/-- If any row that covers a request wants a yes first, it waits for one. -/
theorem askWins {sites : List Nat} {rows : List Row} {q : Request} {r : Row} (m : r ∈ rows) (c : covers r q = true)
    (a : r.way = .ask) : judge sites rows q ≠ .send := by
  unfold judge
  simp only
  split
  · simp
  · split
    · simp
    · next n =>
      exfalso; apply n
      rw [List.any_eq_true]
      exact ⟨r, List.mem_filter.mpr ⟨m, c⟩, by simp [a]⟩

/-! A redirect. `answers` gives the website that a site sends the reader to. -/
def visited (follow : Bool) (answers : Nat → Option Nat) (host : Nat) : List Nat :=
  match follow, answers host with
  | true, some next => [host, next]
  | _, _ => [host]

theorem noRedirect (answers : Nat → Option Nat) (host : Nat) : visited false answers host = [host] := by
  simp [visited]

/-- Why a redirect is never followed: the website could pass the secret on. -/
theorem redirectLeaks : ∃ answers host other, other ≠ host ∧ other ∈ visited true answers host :=
  ⟨fun _ => some 2, 1, 2, by decide, by decide⟩

/-! Taking the secret out of the answer. `forms` are all the ways in which a
plain copy may be written, and `mark` replaces each one. -/
def clean (forms : List (List Nat)) (mark : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | _, [] => []
  | n + 1, x :: xs =>
    match forms.find? (·.isPrefixOf (x :: xs)) with
    | some f => mark :: clean forms mark n ((x :: xs).drop f.length)
    | none => x :: clean forms mark n xs

theorem copied {forms : List (List Nat)} {mark : Nat} : ∀ (n : Nat) (body t : List Nat), mark ∉ t →
    t <+: clean forms mark n body → t <+: body := by
  intro n
  induction n with
  | zero => intro body t _ h; simp [clean] at h; simp [h]
  | succ n ih =>
    intro body t free h
    cases body with
    | nil => simpa [clean] using h
    | cons x xs =>
      cases t with
      | nil => exact List.nil_prefix
      | cons c t =>
        simp only [List.mem_cons, not_or] at free
        unfold clean at h
        split at h
        · exact absurd (List.cons_prefix_cons.mp h).1.symm free.1
        · have ⟨e, h⟩ := List.cons_prefix_cons.mp h
          exact List.cons_prefix_cons.mpr ⟨e, ih xs t free.2 h⟩

/-- Afterwards no listed form of the secret is anywhere in the answer. -/
theorem gone {forms : List (List Nat)} {mark : Nat} {f : List Nat} (listed : f ∈ forms) (some_ : f ≠ []) (free : mark ∉ f) :
    ∀ (n : Nat) (body : List Nat), ¬ f <:+: clean forms mark n body := by
  intro n
  induction n with
  | zero => intro body h; simp [clean] at h; exact some_ h
  | succ n ih =>
    intro body h
    cases body with
    | nil => simp [clean] at h; exact some_ h
    | cons x xs =>
      unfold clean at h
      split at h
      · rcases List.infix_cons_iff.mp h with p | i
        · cases f with
          | nil => exact some_ rfl
          | cons c s =>
            have := (List.cons_prefix_cons.mp p).1
            simp [this] at free
        · exact ih _ i
      · next no =>
        rcases List.infix_cons_iff.mp h with p | i
        · have whole : f <+: clean forms mark (n + 1) (x :: xs) := by
            unfold clean; rw [no]; exact p
          have := List.find?_eq_none.mp no f listed
          exact this (List.isPrefixOf_iff_prefix.mpr (copied _ _ _ free whole))
        · exact ih _ i

/-- Shortening the cleaned answer is safe. -/
theorem goneAfterCut {forms : List (List Nat)} {mark : Nat} {f : List Nat} (listed : f ∈ forms) (some_ : f ≠ []) (free : mark ∉ f)
    (n k : Nat) (body : List Nat) : ¬ f <:+: (clean forms mark n body).take k :=
  fun h => gone listed some_ free n body (h.trans (List.take_prefix _ _).isInfix)

/-- Why cleaning comes before shortening: the other way round, most of the
secret can be left at the end. -/
theorem cutFirstLeaks : ∃ secret body : List Nat, (clean [secret] 0 10 (body.take 4)) = [9, 1, 2, 3] ∧ secret = [1, 2, 3, 4] ∧ body = [9, 1, 2, 3, 4] :=
  ⟨[1, 2, 3, 4], [9, 1, 2, 3, 4], by decide, rfl, rfl⟩

end Vaults.Requests
