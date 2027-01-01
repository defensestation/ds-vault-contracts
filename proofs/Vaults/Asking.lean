/-!
A service asks, and a person answers ("services" in the format). `body` stands
for the exact bytes of a request.
-/
namespace Vaults.Asking

structure Request where
  app : Nat
  body : Nat
  id : Nat            -- drawn by the host, and later the nonce of the approval
deriving DecidableEq

structure State where
  next : Nat          -- no ID from here on was drawn
  waiting : List Request
  approved : List Request
  done : List Request
  yes : List Request  -- what a person saw and agreed to. Only for the proofs.

def start : State := ⟨0, [], [], [], []⟩

inductive Step : State → State → Prop
  -- Anything a service does by itself.
  | ask (s : State) (app body : Nat) : Step s {s with next := s.next + 1, waiting := ⟨app, body, s.next⟩ :: s.waiting}
  | use (s : State) (q : Request) (m : q ∈ s.approved) : Step s {s with approved := s.approved.filter (· ≠ q), done := q :: s.done}
  -- A person, who is shown the bytes of the request itself.
  | agree (s : State) (q : Request) (m : q ∈ s.waiting) :
      Step s {s with waiting := s.waiting.filter (· ≠ q), approved := q :: s.approved, yes := q :: s.yes}
  | refuse (s : State) (q : Request) : Step s {s with waiting := s.waiting.filter (· ≠ q)}
  -- Time passes, or the owner ends a permission.
  | expire (s : State) (q : Request) : Step s {s with approved := s.approved.filter (· ≠ q)}

inductive Reach : State → State → Prop
  | here (s : State) : Reach s s
  | next {s t u : State} (path : Reach s t) (step : Step t u) : Reach s u

structure Good (s : State) : Prop where
  drawn : ∀ q, q ∈ s.waiting ∨ q ∈ s.yes → q.id < s.next
  agreed : ∀ q, q ∈ s.approved ∨ q ∈ s.done → q ∈ s.yes
  open_ : ∀ q ∈ s.waiting, q ∉ s.yes
  unused : ∀ q ∈ s.approved, q ∉ s.done
  once : s.done.Nodup

theorem step {s t : State} (g : Good s) (h : Step s t) : Good t := by
  cases h with
  | ask app body =>
    refine ⟨?_, g.agreed, ?_, g.unused, g.once⟩
    · intro q m
      simp only [List.mem_cons] at m ⊢
      rcases m with (rfl | m) | m
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (g.drawn q (.inl m))
      · exact Nat.lt_succ_of_lt (g.drawn q (.inr m))
    · intro q m y
      simp only [List.mem_cons] at m
      rcases m with rfl | m
      · exact Nat.lt_irrefl _ (g.drawn _ (.inr y))
      · exact g.open_ q m y
  | use q m =>
    refine ⟨g.drawn, ?_, g.open_, ?_, List.nodup_cons.mpr ⟨g.unused q m, g.once⟩⟩
    · intro r h
      simp only [List.mem_filter, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact g.agreed r (.inl h.1)
      · exact g.agreed _ (.inl m)
      · exact g.agreed r (.inr h)
    · intro r h
      simp only [List.mem_filter, decide_eq_true_eq] at h
      simp only [List.mem_cons, not_or]
      exact ⟨h.2, g.unused r h.1⟩
  | agree q m =>
    refine ⟨?_, ?_, ?_, ?_, g.once⟩
    · intro r h
      simp only [List.mem_filter, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact g.drawn r (.inl h.1)
      · exact g.drawn _ (.inl m)
      · exact g.drawn r (.inr h)
    · intro r h
      simp only [List.mem_cons] at h ⊢
      rcases h with (rfl | h) | h
      · exact .inl rfl
      · exact .inr (g.agreed r (.inl h))
      · exact .inr (g.agreed r (.inr h))
    · intro r h
      simp only [List.mem_filter, decide_eq_true_eq] at h
      simp only [List.mem_cons, not_or]
      exact ⟨h.2, g.open_ r h.1⟩
    · intro r h
      simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact fun d => g.open_ _ m (g.agreed _ (.inr d))
      · exact g.unused r h
  | refuse q =>
    exact ⟨fun r h => g.drawn r (h.imp (fun h => (List.mem_filter.mp h).1) id), g.agreed,
      fun r h => g.open_ r (List.mem_filter.mp h).1, g.unused, g.once⟩
  | expire q =>
    exact ⟨g.drawn, fun r h => g.agreed r (h.imp (fun h => (List.mem_filter.mp h).1) id), g.open_,
      fun r h => g.unused r (List.mem_filter.mp h).1, g.once⟩

theorem always {s : State} (path : Reach start s) : Good s := by
  generalize e : start = a at path
  induction path with
  | here => subst e; constructor <;> simp [start]
  | next _ h ih => exact step ih h

/-- Everything that was done, a person saw and agreed to, byte for byte. -/
theorem onlyAgreed {s : State} (path : Reach start s) {q : Request} (m : q ∈ s.done) : q ∈ s.yes :=
  (always path).agreed q (.inr m)

/-- One yes is good for one use. -/
theorem oneUse {s : State} (path : Reach start s) : s.done.Nodup := (always path).once

/-- Until a person agrees, a service can ask as often as it likes and nothing happens. -/
theorem noYesNothing {s : State} (path : Reach start s) (none : s.yes = []) : s.done = [] := by
  cases e : s.done with
  | nil => rfl
  | cons q qs => have := onlyAgreed path (q := q) (by simp [e]); rw [none] at this; cases this

/-! Why the request is kept as its exact bytes and the digest is computed from
them. If the service sends a text and a digest, a person can read one thing
and approve another. -/
structure Loose where
  shown : Nat
  digest : Nat

theorem looseMisleads (digestOf : Nat → Nat) (differ : digestOf 1 ≠ digestOf 2) :
    ∃ q : Loose, q.shown = 1 ∧ q.digest = digestOf 2 ∧ q.digest ≠ digestOf q.shown :=
  ⟨⟨1, digestOf 2⟩, rfl, rfl, fun h => differ h.symm⟩

end Vaults.Asking
