import Vaults.Approvals
import Vaults.Release

namespace Vaults.Boundary
open Approvals

-- An inner delivery is addressed to a recipient pin chosen at approval.
-- A client has no argument that can redirect it. Outputs model permissible
-- operations, not the bytes produced by a cryptographic provider.
inductive Result where
  | deny
  | encryptedFor (recipient : Nat)
  | signDigest (digest : Nat)
deriving DecidableEq

structure Grant where
  ticket : Ticket
  recipient : Nat

instance (policy : Release.Policy) : Decidable (Release.current policy) := by
  unfold Release.current
  infer_instance

def run (policy : Release.Policy) (s : State) (g : Grant) (q : Request) :
    State × Result :=
  if Release.current policy then
    let (next, ok) := consume s g.ticket q
    if ok then
      match g.ticket.requested.action with
      | .deliver => (next, .encryptedFor g.recipient)
      | .sign d => (next, .signDigest d)
    else (next, .deny)
  else (s, .deny)

theorem suspended (policy : Release.Policy) (s : State) (g : Grant) (q : Request)
    (h : ¬ Release.current policy) : run policy s g q = (s, .deny) := by
  simp [run, h]

theorem successful (policy : Release.Policy) (s : State) (g : Grant) (q : Request)
    (h : (run policy s g q).2 ≠ .deny) :
    Release.current policy ∧ allowed s g.ticket q ∧
    (run policy s g q).1.spent = true := by
  by_cases cur : Release.current policy
  · by_cases a : allowed s g.ticket q
    · refine ⟨cur, a, ?_⟩
      cases act : g.ticket.requested.action <;> simp [run, cur, consume, a, act]
    · simp [run, cur, consume, a] at h
  · simp [run, cur] at h

theorem deliveryBound (policy : Release.Policy) (s : State) (g : Grant) (q : Request)
    (recipient : Nat) (h : (run policy s g q).2 = .encryptedFor recipient) :
    q.caller = g.ticket.requested.caller ∧ q.action = .deliver ∧ recipient = g.recipient := by
  obtain ⟨cur, a, _⟩ := successful policy s g q (by rw [h]; simp)
  have eq := a.2.2.2
  cases act : g.ticket.requested.action <;> simp [run, cur, consume, a, act] at h
  simp [eq, act, h]

theorem signatureBound (policy : Release.Policy) (s : State) (g : Grant) (q : Request)
    (digest : Nat) (h : (run policy s g q).2 = .signDigest digest) :
    q = g.ticket.requested ∧ q.action = .sign digest := by
  obtain ⟨cur, a, _⟩ := successful policy s g q (by rw [h]; simp)
  have eq := a.2.2.2
  cases act : g.ticket.requested.action <;> simp [run, cur, consume, a, act] at h
  simp [eq, act, h]

-- Concrete witness against the vacuous implementation that rejects everything.
example :
    let m : Release.Manifest := ⟨1, 99, 2, 1, 20⟩
    let p : Release.Policy := ⟨1, 1, 1, m, 5, 10, none⟩
    let q : Request := ⟨3, .deliver⟩
    let g : Grant := ⟨⟨q, 1, 10⟩, 7⟩
    (run p ⟨1, 5, false⟩ g q).2 = .encryptedFor 7 := by decide

end Vaults.Boundary
