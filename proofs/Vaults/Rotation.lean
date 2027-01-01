/-!
Changing a password on a schedule ("services" in the format). The host may stop
between any two steps, and an answer from the provider may get lost.
-/
namespace Vaults.Rotation

structure State where
  provider : Nat          -- the password that the provider accepts
  current : Nat
  pending : Option Nat
  previous : List Nat
deriving Repr

def known (s : State) (p : Nat) : Prop := p = s.current ∨ s.pending = some p

inductive Step : State → State → Prop
  | start (s : State) (p : Nat) (none : s.pending = none) (fresh : p ≠ s.current) : Step s {s with pending := some p}
  -- The provider takes the pending password. The host may never hear so.
  | set (s : State) (p : Nat) (is : s.pending = some p) (login : s.provider = s.current) : Step s {s with provider := p}
  -- Only after a login with the pending password worked.
  | finish (s : State) (p : Nat) (is : s.pending = some p) (works : s.provider = p) :
      Step s ⟨s.provider, p, none, [s.current]⟩

inductive Reach : State → State → Prop
  | here (s : State) : Reach s s
  | next {s t u : State} (path : Reach s t) (step : Step t u) : Reach s u

theorem step {s t : State} (ok : known s s.provider) (h : Step s t) : known t t.provider := by
  cases h with
  | start p none fresh =>
    rcases ok with h | h
    · exact .inl h
    · rw [none] at h; cases h
  | set p is login => exact .inr is
  | finish p is works => exact .inl works

/-- Wherever the work stops, the vault holds the password that works. -/
theorem neverLockedOut {s t : State} (ok : s.provider = s.current) (path : Reach s t) : known t t.provider := by
  induction path with
  | here => exact .inl ok
  | next _ h ih => exact step ih h

/-- Once a change is finished, the current password is the one that works. -/
theorem finished {s t : State} (ok : s.provider = s.current) (path : Reach s t) (none : t.pending = none) :
    t.provider = t.current := by
  rcases neverLockedOut ok path with h | h
  · exact h
  · rw [none] at h; cases h

/-- The password before the last one stays in the vault as previous. -/
theorem oldKept {s t : State} {p : Nat} (is : s.pending = some p) (h : Step s t) (done : t.pending = none) :
    s.current ∈ t.previous := by
  cases h with
  | start q none _ => rw [is] at none; cases none
  | set q _ _ => simp only at done; rw [is] at done; cases done
  | finish q _ _ => simp

/-- Why the new password is saved first: set it at the provider before that,
stop there, and nobody has it. -/
theorem providerFirstLosesIt : ∃ s : State, s.pending = none ∧ s.provider = s.current ∧ ¬ known {s with provider := 2} 2 :=
  ⟨⟨1, 1, none, []⟩, rfl, rfl, by simp [known]⟩

/-- Why a second pending password is never made: the provider may already have
taken the first one. -/
theorem secondPendingLosesIt : ∃ s : State, known s s.provider ∧ s.pending = some 2 ∧ ¬ known {s with pending := some 3} s.provider :=
  ⟨⟨2, 1, some 2, []⟩, .inr rfl, rfl, by simp [known]⟩

/-! What a host does with a request for a key it holds. -/
inductive Use | get | sign | wrap | unwrap
deriving DecidableEq

inductive Value | plain (n : Nat) | signing (n : Nat) | wrapping (n : Nat)
deriving DecidableEq

inductive Answer | values (vs : List Value) | signature | dataKey | denied
deriving DecidableEq

def answer (allowed : Bool) (u : Use) (vs : List Value) : Answer :=
  if !allowed then .denied else
  match u with
  | .get => match vs.filter (fun v => match v with | .plain _ => true | _ => false) with
    | [] => .denied
    | xs => .values xs
  | .sign => if vs.any (fun v => match v with | .signing _ => true | _ => false) then .signature else .denied
  | _ => if vs.any (fun v => match v with | .wrapping _ => true | _ => false) then .dataKey else .denied

/-- No request returns a signing or wrapping key, whatever is allowed. -/
theorem keysStay {allowed : Bool} {u : Use} {vs xs : List Value} (h : answer allowed u vs = .values xs) :
    ∀ v ∈ xs, ∃ n, v = .plain n := by
  unfold answer at h
  split at h
  · cases h
  · cases u with
    | get =>
      simp only at h
      generalize eq : vs.filter _ = ys at h
      cases ys with
      | nil => cases h
      | cons y ys =>
        injection h with h; subst h
        intro v m
        rw [← eq] at m
        have := (List.mem_filter.mp m).2
        cases v with
        | plain n => exact ⟨n, rfl⟩
        | signing n => simp at this
        | wrapping n => simp at this
    | sign => simp only at h; split at h <;> cases h
    | wrap => simp only at h; split at h <;> cases h
    | unwrap => simp only at h; split at h <;> cases h

theorem nothingUnlessAllowed (u : Use) (vs : List Value) : answer false u vs = .denied := by simp [answer]

end Vaults.Rotation
