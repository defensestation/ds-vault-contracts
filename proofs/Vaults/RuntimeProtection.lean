namespace Vaults.RuntimeProtection

-- The assessor supplies the target. Findings are abstract results, not
-- measurements of a platform, compiler, or running program.
structure Target where
  holdsRoot : Bool
  memory : Bool
  dumps : Bool
  hardware : Bool

inductive Finding where
  | pass | outside | unavailable | failed | unknown
deriving DecidableEq

structure Report where
  isolation : Finding
  lifetime : Finding
  constantTime : Finding
  memory : Finding
  dumps : Finding
  hardware : Finding
deriving DecidableEq

def required (supported : Bool) : Finding :=
  if supported then .pass else .unavailable

def expected (t : Target) : Report :=
  ⟨if t.holdsRoot then .pass else .outside, .pass, .pass,
   required t.memory, required t.dumps, required t.hardware⟩

def accepts (t : Target) (r : Report) : Bool := decide (r = expected t)

theorem baseline (t : Target) (r : Report) (h : accepts t r = true) :
    r.lifetime = .pass ∧ r.constantTime = .pass := by
  simp [accepts] at h
  rw [h]
  exact ⟨rfl, rfl⟩

theorem isolation (t : Target) (r : Report) (h : accepts t r = true) :
    r.isolation = .pass ↔ t.holdsRoot = true := by
  simp [accepts] at h
  rw [h]
  cases ht : t.holdsRoot <;> simp [expected, ht]

theorem noDowngrade (t : Target) (r : Report) (h : accepts t r = true) :
    (r.memory = .pass ↔ t.memory = true) ∧
    (r.dumps = .pass ↔ t.dumps = true) ∧
    (r.hardware = .pass ↔ t.hardware = true) := by
  simp [accepts] at h
  rw [h]
  simp [expected, required]

-- The session tracks handles to live loans, not the bytes or caller copies.
-- Ticket numbers never wrap or get reused, including across unlocks.
structure Session where
  unlocked : Bool
  nextId : Nat
  live : List Nat

def invalidate (s : Session) : Session := ⟨false, s.nextId, []⟩

inductive Event where
  | close
  | start (report : Report)
  | borrow
  | finish (ticket : Nat) (success : Bool)

def canReturn (s : Session) (ticket : Nat) (success : Bool) : Bool :=
  s.unlocked && success && s.live.contains ticket

def step (t : Target) (s : Session) : Event → Session
  | .close => invalidate s
  | .start r => ⟨accepts t r, s.nextId, []⟩
  | .borrow => if s.unlocked then ⟨true, s.nextId + 1, s.nextId :: s.live⟩ else s
  | .finish id _ => { s with live := s.live.filter (· != id) }

theorem rejectedStart (t : Target) (s : Session) (r : Report) (h : accepts t r = false) :
    step t s (.start r) = invalidate s := by
  simp [step, h, invalidate]

theorem closeClearsAll (t : Target) (s : Session) :
    (step t s .close).live = [] ∧ (step t s .close).unlocked = false := by
  exact ⟨rfl, rfl⟩

theorem lockedCannotBorrow (t : Target) (s : Session) (h : s.unlocked = false) :
    step t s .borrow = s := by simp [step, h]

theorem finishClearsLoan (t : Target) (s : Session) (id : Nat) (success : Bool) :
    id ∉ (step t s (.finish id success)).live := by simp [step]

theorem failureCannotReturn (s : Session) (id : Nat) :
    canReturn s id false = false := by simp [canReturn]

-- Once a ticket is retired and below the allocation counter, no sequence
-- of closes, fresh sessions, borrows or completions can revive it.
def retired (s : Session) (id : Nat) : Prop := id < s.nextId ∧ id ∉ s.live

theorem staysRetired (t : Target) (s : Session) (id : Nat) (e : Event) (h : retired s id) :
    retired (step t s e) id := by
  obtain ⟨lt, gone⟩ := h
  cases e with
  | close => exact ⟨lt, by simp [step, invalidate]⟩
  | start _ => exact ⟨lt, by simp [step]⟩
  | borrow =>
    cases hs : s.unlocked <;> simp [retired, step, hs, lt, gone, Nat.ne_of_lt lt, Nat.lt_succ_of_lt lt]
  | finish _ _ => exact ⟨lt, by simp [step, gone]⟩

theorem noLateReturn (t : Target) (s : Session) (id : Nat) (h : retired s id)
    (events : List Event) : canReturn (events.foldl (step t) s) id true = false := by
  induction events generalizing s with
  | nil => simp [canReturn, h.2]
  | cons e es ih => exact ih _ (staysRetired t s id e h)

def initial : Session := ⟨false, 0, []⟩
def issued (s : Session) : Prop := ∀ id ∈ s.live, id < s.nextId

theorem stepIssued (t : Target) (s : Session) (e : Event) (h : issued s) :
    issued (step t s e) := by
  cases e with
  | close => simp [issued, step, invalidate]
  | start _ => simp [issued, step]
  | borrow =>
    cases hs : s.unlocked
    · simpa [step, hs] using h
    · intro id hit
      simp [step, hs] at hit ⊢
      rcases hit with same | old
      · exact same ▸ Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h id old)
  | finish _ _ =>
    intro id hit
    simp [step] at hit
    exact h id hit.1

theorem traceIssued (t : Target) (events : List Event) :
    issued (events.foldl (step t) initial) := by
  have keep (s : Session) (h : issued s) : issued (events.foldl (step t) s) := by
    induction events generalizing s with
    | nil => exact h
    | cons e es ih => exact ih _ (stepIssued t s e h)
  exact keep initial (by simp [issued, initial])

theorem closePermanentlyRevokes (t : Target) (before after : List Event) (id : Nat)
    (live : id ∈ (before.foldl (step t) initial).live) :
    canReturn (after.foldl (step t) (invalidate (before.foldl (step t) initial))) id true = false := by
  apply noLateReturn
  exact ⟨traceIssued t before id live, by simp [invalidate]⟩

theorem finishPermanentlyRevokes (t : Target) (before after : List Event) (id : Nat)
    (live : id ∈ (before.foldl (step t) initial).live) (success : Bool) :
    canReturn (after.foldl (step t) (step t (before.foldl (step t) initial)
      (.finish id success))) id true = false := by
  apply noLateReturn
  exact ⟨traceIssued t before id live, finishClearsLoan t _ id success⟩

theorem finishPreservesOtherLoans (t : Target) (s : Session) (old current : Nat)
    (distinct : current ≠ old) (success : Bool) :
    canReturn (step t s (.finish old success)) current true = canReturn s current true := by
  simp [canReturn, step, distinct]

end Vaults.RuntimeProtection
