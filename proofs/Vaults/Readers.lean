/-!
Read-only members. Signatures are ideal: a save names the device that made it.
`reads` says who holds the present root. A device keeps every root it had.
-/
namespace Vaults.Readers

structure State where
  writers : List Nat
  readers : List Nat
  blocked : List Nat
  epoch : Nat              -- which root is in use
  roots : Nat → Nat → Prop -- device, root

inductive Step : State → State → Prop
  | save (s : State) (d : Nat) (writes : d ∈ s.writers) : Step s s
  | enroll (s : State) (by' d : Nat) (writes : by' ∈ s.writers) (new : d ∉ s.writers ∧ d ∉ s.blocked) :
      Step s {s with writers := d :: s.writers, readers := s.readers.filter (· ≠ d), roots := fun x r => s.roots x r ∨ (x = d ∧ r = s.epoch)}
  | addReader (s : State) (by' d : Nat) (writes : by' ∈ s.writers) (other : by' ≠ d) (new : d ∉ s.readers ∧ d ∉ s.blocked) :
      Step s {s with writers := s.writers.filter (· ≠ d), readers := d :: s.readers, roots := fun x r => s.roots x r ∨ (x = d ∧ r = s.epoch)}
  | remove (s : State) (by' d : Nat) (writes : by' ∈ s.writers) (other : by' ≠ d) :
      Step s {s with writers := s.writers.filter (· ≠ d), readers := s.readers.filter (· ≠ d), blocked := d :: s.blocked}
  | rotate (s : State) (by' : Nat) (ws rs : List Nat) (writes : by' ∈ ws) (keptW : ∀ d ∈ ws, d ∈ s.writers) (keptR : ∀ d ∈ rs, d ∈ s.readers) :
      Step s ⟨ws, rs, (s.writers ++ s.readers).filter (fun d => d ∉ ws ∧ d ∉ rs) ++ s.blocked, s.epoch + 1,
        fun x r => s.roots x r ∨ ((x ∈ ws ∨ x ∈ rs) ∧ r = s.epoch + 1)⟩

/-- Nobody is on two lists, and only listed devices got the present root. -/
def Good (s : State) : Prop :=
  (∀ d, d ∈ s.readers → d ∉ s.writers) ∧ (∀ d, d ∈ s.blocked → d ∉ s.writers ∧ d ∉ s.readers) ∧
  (∀ d r, s.roots d r → r ≤ s.epoch) ∧ (∀ d, d ∈ s.writers ∨ d ∈ s.readers → s.roots d s.epoch)

theorem staysGood {s t : State} (good : Good s) (h : Step s t) : Good t := by
  obtain ⟨apart, shut, past, have'⟩ := good
  cases h with
  | save d _ => exact ⟨apart, shut, past, have'⟩
  | enroll by' d writes new =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x m; simp only [List.mem_filter, decide_eq_true_eq] at m
      simp only [List.mem_cons, not_or]; exact ⟨m.2, apart x m.1⟩
    · intro x m; have := shut x m
      have ne : x ≠ d := fun e => new.2 (e ▸ m)
      simp [ne, this.1, this.2]
    · rintro x r (h | ⟨_, h⟩); exact past x r h; simp [h]
    · intro x m; simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at m
      rcases m with (h | h) | h
      · exact .inr ⟨h, rfl⟩
      · exact .inl (have' x (.inl h))
      · exact .inl (have' x (.inr h.1))
  | addReader by' d writes other new =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x m; simp only [List.mem_cons] at m
      simp only [List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not]
      rcases m with h | h
      · exact fun _ => h
      · exact fun w => absurd w (apart x h)
    · intro x m; have := shut x m
      have ne : x ≠ d := fun e => new.2 (e ▸ m)
      simp [ne, this.1, this.2]
    · rintro x r (h | ⟨_, h⟩); exact past x r h; simp [h]
    · intro x m; simp only [List.mem_cons, List.mem_filter, decide_eq_true_eq] at m
      rcases m with h | h | h
      · exact .inl (have' x (.inl h.1))
      · exact .inr ⟨h, rfl⟩
      · exact .inl (have' x (.inr h))
  | remove by' d writes other =>
    refine ⟨?_, ?_, past, ?_⟩
    · intro x m; simp only [List.mem_filter] at m ⊢; exact fun w => apart x m.1 w.1
    · intro x m; simp only [List.mem_cons] at m
      simp only [List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not]
      rcases m with h | h
      · exact ⟨fun _ => h, fun _ => h⟩
      · exact ⟨fun w => absurd w (shut x h).1, fun w => absurd w (shut x h).2⟩
    · intro x m; simp only [List.mem_filter] at m
      exact have' x (m.imp And.left And.left)
  | rotate by' ws rs writes keptW keptR =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact fun x m w => apart x (keptR x m) (keptW x w)
    · intro x m; simp only [List.mem_append, List.mem_filter, decide_eq_true_eq] at m
      rcases m with h | h
      · exact h.2
      · exact ⟨fun w => (shut x h).1 (keptW x w), fun w => (shut x h).2 (keptR x w)⟩
    · rintro x r (h | ⟨_, h⟩)
      · exact Nat.le_succ_of_le (past x r h)
      · simp [h]
    · exact fun x m => .inr ⟨m, rfl⟩

inductive Reach : State → State → Prop
  | here (s : State) : Reach s s
  | next {s t u : State} (path : Reach s t) (step : Step t u) : Reach s u

theorem reachGood {s t : State} (good : Good s) (path : Reach s t) : Good t := by
  induction path with
  | here => exact good
  | next _ h ih => exact staysGood ih h

/-- In any state that can come about, a reader has the root and can't save. -/
theorem readersOnlyRead {s t : State} {d : Nat} (good : Good s) (path : Reach s t) (reads : d ∈ t.readers) :
    t.roots d t.epoch ∧ d ∉ t.writers :=
  ⟨(reachGood good path).2.2.2 d (.inr reads), (reachGood good path).1 d reads⟩

/-- A reader who is left out of a change of root never gets the new one. -/
theorem leftOut {s t : State} {d : Nat} (good : Good s) (h : Step s t) (new : t.epoch = s.epoch + 1)
    (outW : d ∉ t.writers) (outR : d ∉ t.readers) : ¬ t.roots d t.epoch := by
  cases h with
  | rotate by' ws rs _ _ _ =>
    rintro (h | ⟨h, _⟩)
    · have : s.epoch + 1 ≤ s.epoch := good.2.2.1 d _ h
      omega
    · exact h.elim outW outR
  | _ => exfalso; (try simp only at new); omega

/-- The limit: removing a reader without changing the root leaves it able to
open whatever it can still fetch. -/
theorem removedStillReads {s : State} {by' d : Nat} (good : Good s) (reads : d ∈ s.readers) (w : by' ∈ s.writers) (o : by' ≠ d) :
    ∃ t, Step s t ∧ d ∉ t.readers ∧ t.roots d t.epoch :=
  ⟨_, .remove s by' d w o, by simp, good.2.2.2 d (.inr reads)⟩

end Vaults.Readers
