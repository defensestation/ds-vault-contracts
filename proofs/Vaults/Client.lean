import Vaults.Runtime

namespace Vaults.Client
open Runtime

-- Client-side response correlation. A trusted adapter supplies verified
-- signature and pin checks and matches a response to a local session.
inductive Reply where
  | denied
  | signature (digest : Id)
  | envelope (recipient : Id)
deriving DecidableEq

structure Pending where
  session : Id
  op : ClientOp
  recipient : Id
  finished : Bool := false

structure Response where
  session : Id
  ticket : Id
  verified : Bool
  payload : Reply

def expected (p : Pending) : Reply :=
  match p.op with
  | .sign _ d => .signature d
  | .redeem _ => .envelope p.recipient

def accept (p : Pending) (r : Response) : Pending × Bool :=
  if p.finished = false ∧ r.verified = true ∧ r.session = p.session ∧
      r.ticket = p.op.id ∧ r.payload = expected p then
    ({p with finished := true}, true)
  else (p, false)

theorem correlated (p : Pending) (r : Response) (h : (accept p r).2 = true) :
    r.verified = true ∧ r.session = p.session ∧ r.ticket = p.op.id ∧
    r.payload = expected p := by
  unfold accept at h
  split at h
  · rename_i ok
    exact ok.2
  · contradiction

theorem noSecondAcceptance (p : Pending) (first second : Response)
    (h : (accept p first).2 = true) :
    (accept (accept p first).1 second).2 = false := by
  have done : (accept p first).1.finished = true := by
    unfold accept at *
    split <;> simp_all
  generalize accept p first = pair at done ⊢
  simp [accept, done]

theorem noRedirect (p : Pending) (r : Response) (h : (accept p r).2 = true)
    (id : Id) (delivery : r.payload = .envelope id) : id = p.recipient := by
  have payload := (correlated p r h).2.2.2
  rw [delivery] at payload
  cases op : p.op <;> simp [expected, op] at payload
  exact payload

end Vaults.Client
