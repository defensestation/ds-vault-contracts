namespace Vaults.Sync

-- A workload is a list of arrivals per public tick. Values in a trace are
-- (published bytes, distributor bytes). Internal queue lengths are private.
structure Batch where
  real : Nat
  cover : Nat
  backlog : Nat

def batch (slots pending : Nat) : Batch :=
  let sent := min slots pending
  ⟨sent, slots - sent, pending - sent⟩

theorem conservation (slots pending : Nat) :
    (batch slots pending).real + (batch slots pending).backlog = pending := by
  exact Nat.add_sub_of_le (Nat.min_le_right slots pending)

theorem fixedSize (slots pending : Nat) :
    (batch slots pending).real + (batch slots pending).cover = slots := by
  exact Nat.add_sub_of_le (Nat.min_le_left slots pending)

def observe (slots width queued : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | n :: ns =>
    let b := batch slots (queued + n)
    let size := (b.real + b.cover) * width
    (size, size) :: observe slots width b.backlog ns

theorem schedule (slots width queued : Nat) (ns : List Nat) :
    observe slots width queued ns =
      List.replicate ns.length (slots * width, slots * width) := by
  induction ns generalizing queued with
  | nil => rfl
  | cons n ns ih =>
    simp only [observe, fixedSize, ih, List.length_cons, List.replicate_succ]

theorem sameTrace (slots width q₁ q₂ : Nat) (xs ys : List Nat)
    (h : xs.length = ys.length) :
    observe slots width q₁ xs = observe slots width q₂ ys := by
  rw [schedule, schedule, h]

-- A checkpoint is ordered oldest to newest. Commitments are abstract IDs,
-- with authenticated membership and chain validation assumed by the caller.
abbrev History := List Nat

def extendsPin (old offered : History) : Prop :=
  ∃ suffix, offered = old ++ suffix

theorem noTruncation (old offered : History) (h : extendsPin old offered) :
    old.length ≤ offered.length := by
  obtain ⟨suffix, rfl⟩ := h
  simp

theorem equalLengthAgreement (old offered : History) (h : extendsPin old offered)
    (same : offered.length = old.length) : old = offered := by
  obtain ⟨suffix, rfl⟩ := h
  have empty : suffix = [] := by simpa using same
  simp [empty]

theorem transitivePin (a b c : History) (ab : extendsPin a b) (bc : extendsPin b c) :
    extendsPin a c := by
  obtain ⟨x, rfl⟩ := ab
  obtain ⟨y, rfl⟩ := bc
  exact ⟨x ++ y, List.append_assoc a x y⟩

-- Losing an external checkpoint removes any evidence of a missing suffix.
theorem emptyPinAccepts (offered : History) : extendsPin [] offered := by
  exact ⟨offered, rfl⟩

end Vaults.Sync
