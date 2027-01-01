namespace Vaults.Approvals

-- One ticket, one owner, serialized transitions. A trusted host supplies identity
-- and time. The delivery destination is fixed at issue and never supplied by a redeeming client.
inductive Action where
  | sign (digest : Nat)
  | deliver
deriving DecidableEq

structure Request where
  caller : Nat
  action : Action
deriving DecidableEq

structure Ticket where
  requested : Request
  revision : Nat
  deadline : Nat

structure State where
  current : Nat
  now : Nat
  spent : Bool

def allowed (s : State) (p : Ticket) (q : Request) : Prop :=
  s.spent = false ∧ s.current = p.revision ∧ s.now < p.deadline ∧ q = p.requested

instance (s : State) (p : Ticket) (q : Request) : Decidable (allowed s p q) := by
  unfold allowed
  infer_instance

def consume (s : State) (p : Ticket) (q : Request) : State × Bool :=
  if allowed s p q then ({s with spent := true}, true) else (s, false)

theorem boundRequest (s : State) (p : Ticket) (q : Request)
    (h : (consume s p q).2 = true) : q = p.requested := by
  by_cases a : allowed s p q
  · exact a.2.2.2
  · simp [consume, a] at h

theorem oneUse (s : State) (p : Ticket) (q r : Request)
    (h : (consume s p q).2 = true) :
    (consume (consume s p q).1 p r).2 = false := by
  by_cases a : allowed s p q
  · have used : (consume s p q).1 = {s with spent := true} := by simp [consume, a]
    rw [used]
    simp [consume, allowed]
  · simp [consume, a] at h

theorem staleRevision (s : State) (p : Ticket) (q : Request)
    (h : p.revision < s.current) : consume s p q = (s, false) := by
  have neq : s.current ≠ p.revision := Nat.ne_of_gt h
  simp [consume, allowed, neq]

theorem expired (s : State) (p : Ticket) (q : Request)
    (h : p.deadline ≤ s.now) : consume s p q = (s, false) := by
  simp [consume, allowed, Nat.not_lt.mpr h]

-- A ticket ID is never reused. This is the projection of one issued ticket
-- out of the owner map. Cancellation is terminal, and a revision change
-- invalidates every pending ticket, including those of non-revoked callers.
inductive Event where
  | attempt (q : Request)
  | cancel
  | advance
  | tick (elapsed : Nat)

def step (p : Ticket) (s : State) : Event → State × Bool
  | .attempt q => consume s p q
  | .cancel => ({s with spent := true}, false)
  | .advance => ({s with current := s.current + 1, spent := true}, false)
  | .tick n => ({s with now := s.now + n}, false)

-- Count successful decisions on an arbitrary finite trace. A successful
-- decision may still be followed by failure of the actual key operation.
def uses (p : Ticket) (s : State) : List Event → Nat
  | [] => 0
  | e :: es =>
    let (next, ok) := step p s e
    (if ok then 1 else 0) + uses p next es

theorem deniedUnchanged (s : State) (p : Ticket) (q : Request)
    (h : ¬ allowed s p q) : consume s p q = (s, false) := by
  simp [consume, h]

theorem terminal (p : Ticket) (s : State) (es : List Event)
    (h : s.spent = true) : uses p s es = 0 := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    cases e with
    | attempt q =>
      have no : ¬ allowed s p q := by simp [allowed, h]
      simp [uses, step, deniedUnchanged s p q no, ih s h]
    | cancel => simpa [uses, step] using ih {s with spent := true} rfl
    | advance =>
      simpa [uses, step] using ih {s with current := s.current + 1, spent := true} rfl
    | tick n => simpa [uses, step] using ih {s with now := s.now + n} h

theorem atMostOnce (p : Ticket) (s : State) (es : List Event) : uses p s es ≤ 1 := by
  induction es generalizing s with
  | nil => simp [uses]
  | cons e es ih =>
    cases e with
    | attempt q =>
      by_cases a : allowed s p q
      · have stop := terminal p {s with spent := true} es rfl
        simp [uses, step, consume, a, stop]
      · simpa [uses, step, deniedUnchanged s p q a] using ih s
    | cancel => simpa [uses, step] using ih {s with spent := true}
    | advance =>
      simpa [uses, step] using ih {s with current := s.current + 1, spent := true}
    | tick n => simpa [uses, step] using ih {s with now := s.now + n}

theorem rotationInvalidates (p : Ticket) (s : State) (es : List Event) :
    uses p s (.advance :: es) = 0 := by
  simpa [uses, step] using
    terminal p {s with current := s.current + 1, spent := true} es rfl

-- Issuance at an owner. Zero denotes an unauthenticated caller.
def issuable (revoked : Nat → Bool) (s : State) (p : Ticket) : Prop :=
  p.requested.caller ≠ 0 ∧ revoked p.requested.caller = false ∧
  p.revision = s.current ∧ s.now < p.deadline

instance (revoked : Nat → Bool) (s : State) (p : Ticket) :
    Decidable (issuable revoked s p) := by
  unfold issuable
  infer_instance

theorem revokedCannotIssue (revoked : Nat → Bool) (s : State) (p : Ticket)
    (h : revoked p.requested.caller = true) : ¬ issuable revoked s p := by
  simp [issuable, h]

end Vaults.Approvals
