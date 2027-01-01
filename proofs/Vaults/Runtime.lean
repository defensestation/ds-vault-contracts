import Vaults.Boundary

namespace Vaults.Runtime
open Approvals

-- One owner and one locker. Names are abstract identities, never raw keys.
-- The owner interface and client interface are different types. Only the
-- trusted adapter can provide a caller, time, release evidence or a new pin.
abbrev Id := Nat

inductive ClientOp where
  | sign (ticket digest : Id)
  | redeem (ticket : Id)
deriving DecidableEq

def ClientOp.id : ClientOp → Id
  | .sign i _ | .redeem i => i

def ClientOp.action : ClientOp → Action
  | .sign _ d => .sign d
  | .redeem _ => .deliver

inductive Purpose where
  | password (recipient : Id)
  | signature (digest : Id)

structure Approval where
  caller : Id
  revision : Nat
  deadline : Nat
  purpose : Purpose

def grant (a : Approval) : Boundary.Grant :=
  let (action, pin) := match a.purpose with
    | .password recipient => (Action.deliver, recipient)
    | .signature digest => (Action.sign digest, 0)
  ⟨⟨⟨a.caller, action⟩, a.revision, a.deadline⟩, pin⟩

structure Locker where
  revision : Nat := 1
  wrapVersion : Nat := 1
  dataVersion : Nat := 1
  signingVersion : Nat := 1
  nextId : Nat := 1
  revoked : List Id := []
  pending : List (Id × Boundary.Grant) := []

def view (l : Locker) (now : Nat) : State := ⟨l.revision, now, false⟩

def issue (l : Locker) (now : Nat) (a : Approval) : Locker × Option Id :=
  let g := grant a
  if issuable (fun c => l.revoked.contains c) (view l now) g.ticket then
    ({l with nextId := l.nextId + 1, pending := (l.nextId, g) :: l.pending}, some l.nextId)
  else (l, none)

def cancel (l : Locker) (id : Id) : Locker :=
  {l with pending := l.pending.filter (fun item => item.1 != id)}

inductive Change where
  | rewrap
  | replacePassword
  | rotateSigning
  | revoke (caller : Id)

-- Called only after a successful local key change. A failed change leaves the
-- previous state intact. A duplicate revocation also has no effect.
def change (l : Locker) (c : Change) : Locker :=
  let next := {l with revision := l.revision + 1, pending := []}
  match c with
  | .rewrap => {next with wrapVersion := l.wrapVersion + 1}
  | .replacePassword => {next with wrapVersion := l.wrapVersion + 1, dataVersion := l.dataVersion + 1}
  | .rotateSigning => {next with signingVersion := l.signingVersion + 1}
  | .revoke id =>
    if l.revoked.contains id then l else {next with revoked := id :: l.revoked}

-- The result is a provider instruction. A later provider fault does not
-- restore the ticket. The same lock covers the release and ticket checks.
def dispatch (policy : Release.Policy) (l : Locker) (caller : Id) (op : ClientOp) :
    Locker × Boundary.Result :=
  match l.pending.lookup op.id with
  | none => (l, .deny)
  | some g =>
    let (next, result) := Boundary.run policy (view l policy.now.toNat) g ⟨caller, op.action⟩
    (if next.spent then cancel l op.id else l, result)

theorem absentDenied (p : Release.Policy) (l : Locker) (caller : Id) (op : ClientOp)
    (h : l.pending.lookup op.id = none) : dispatch p l caller op = (l, .deny) := by
  simp [dispatch, h]

theorem removed (l : Locker) (id : Id) : (cancel l id).pending.lookup id = none := by
  unfold cancel
  induction l.pending with
  | nil => rfl
  | cons item rest ih =>
    by_cases h : item.1 = id
    · simpa [h] using ih
    · have no : (id == item.1) = false := by simp [Ne.symm h]
      simp [List.lookup, h, no, ih]

theorem dispatchOnce (p : Release.Policy) (l : Locker) (caller : Id) (op : ClientOp)
    (h : (dispatch p l caller op).2 ≠ .deny) :
    (dispatch p l caller op).1.pending.lookup op.id = none := by
  cases found : l.pending.lookup op.id with
  | none => simp [dispatch, found] at h
  | some g =>
    have ok : (Boundary.run p (view l p.now.toNat) g ⟨caller, op.action⟩).2 ≠ .deny := by
      simpa [dispatch, found] using h
    have spent := (Boundary.successful _ _ _ _ ok).2.2
    simp [dispatch, found, spent, removed]

theorem rewrapPreservesData (l : Locker) :
    (change l .rewrap).dataVersion = l.dataVersion ∧
    (change l .rewrap).pending = [] := by exact ⟨rfl, rfl⟩

theorem changedInvalidates (l : Locker) (c : Change)
    (h : (change l c).revision ≠ l.revision) : (change l c).pending = [] := by
  cases c with
  | revoke id =>
    by_cases was : id ∈ l.revoked
    · simp [change, was] at h
    · simp [change, was]
  | _ => rfl

theorem revokeBlocksIssue (l : Locker) (now : Nat) (a : Approval) :
    (issue (change l (.revoke a.caller)) now a).2 = none := by
  have blocked : (change l (.revoke a.caller)).revoked.contains (grant a).ticket.requested.caller = true := by
    change (change l (.revoke a.caller)).revoked.contains a.caller = true
    by_cases was : a.caller ∈ l.revoked <;> simp [change, was]
  have no := revokedCannotIssue (fun c => (change l (.revoke a.caller)).revoked.contains c)
    (view (change l (.revoke a.caller)) now) (grant a).ticket blocked
  simp only [issue, if_neg no]

end Vaults.Runtime
