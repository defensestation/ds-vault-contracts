import Vaults.KeySharing

namespace Vaults.Exchange
open KeySharing ProviderContracts

-- A single protected recipient and writer. All honest transmissions in
-- this experiment target this recipient. Headers are public to the network
-- adversary here, even though the deployment should conceal them.
structure Context where
  writer : Scope
  reader : Recipient
  generation : Nat
  serial : Nat
  version : Version
deriving DecidableEq

inductive Term where
  | literal (n : Nat)
  | data (v : Version)
  | signing (w : Scope)
  | opening (r : Recipient)
  | pair (a b : Term)
  | sealed (r : Recipient) (body : Term)
  | signed (c : Context) (body : Term)
deriving DecidableEq

def packet (c : Context) :=
  Term.signed c (.sealed c.reader (.data c.version))

structure Network where
  writer : Scope
  reader : Recipient
  sent : List Context

def Honest (n : Network) : Prop :=
  ∀ c ∈ n.sent, c.writer = n.writer ∧ c.reader = n.reader

-- Perfect signatures and recipient encryption. The network can publish,
-- retain, inspect signatures, rearrange, re-encrypt and replay terms.
-- All signing and opening keys outside the two pins may be compromised.
inductive Derives (n : Network) : Term → Prop where
  | observed {c} : c ∈ n.sent → Derives n (packet c)
  | literal (x) : Derives n (.literal x)
  | otherSigner {w} : w ≠ n.writer → Derives n (.signing w)
  | otherReader {r} : r ≠ n.reader → Derives n (.opening r)
  | pair {a b} : Derives n a → Derives n b → Derives n (.pair a b)
  | left {a b} : Derives n (.pair a b) → Derives n a
  | right {a b} : Derives n (.pair a b) → Derives n b
  | encrypt {a} (r) : Derives n a → Derives n (.sealed r a)
  | decrypt {r a} : Derives n (.sealed r a) → Derives n (.opening r) → Derives n a
  | sign {c : Context} {a} : Derives n a → Derives n (.signing c.writer) → Derives n (.signed c a)
  | inspect {c a} : Derives n (.signed c a) → Derives n a

def Safe (n : Network) : Term → Prop
  | .literal _ => True
  | .data _ => False
  | .signing w => w ≠ n.writer
  | .opening r => r ≠ n.reader
  | .pair a b => Safe n a ∧ Safe n b
  | .sealed r a => r = n.reader ∨ Safe n a
  | .signed c a => Safe n a ∧
      (c.writer = n.writer → c ∈ n.sent ∧ a = .sealed c.reader (.data c.version))

theorem invariant {n : Network} (honest : Honest n) {t : Term} (h : Derives n t) :
    Safe n t := by
  induction h with
  | observed member => exact ⟨.inl (honest _ member).2, fun _ => ⟨member,rfl⟩⟩
  | literal => trivial
  | otherSigner ne | otherReader ne => exact ne
  | pair _ _ ha hb => exact ⟨ha,hb⟩
  | left _ h => exact h.1
  | right _ h => exact h.2
  | encrypt _ _ ha => exact .inr ha
  | decrypt _ _ box key => exact Or.resolve_left box key
  | sign _ _ ha key => exact ⟨ha,fun eq => False.elim (key eq)⟩
  | inspect _ h => exact h.1

theorem secrecy {n : Network} (honest : Honest n) (v : Version) :
    ¬ Derives n (.data v) := fun h => invariant honest h

theorem origin {n : Network} (honest : Honest n) {c : Context} {body : Term}
    (pin : c.writer = n.writer) (received : Derives n (.signed c body)) :
    c ∈ n.sent ∧ body = .sealed c.reader (.data c.version) :=
  (invariant honest received).2 pin

-- The trusted pending context includes the recipient, suite, scoped record
-- version, configuration generation and distribution serial. Check the whole
-- signed term. An accepting device keeps a durable receipt per context.
def receive (seen : List Context) (expected : Context) (msg : Term) :=
  if msg = packet expected ∧ expected ∉ seen then (expected :: seen,true) else (seen,false)

theorem authorized {n : Network} (honest : Honest n) {c : Context} {msg : Term}
    {seen : List Context} (pin : c.writer = n.writer) (network : Derives n msg)
    (ok : (receive seen c msg).2 = true) :
    c ∈ n.sent ∧ msg = packet c ∧ c ∉ seen := by
  unfold receive at ok
  split at ok
  · rename_i good
    rw [good.1] at network
    exact ⟨(origin honest pin network).1,good⟩
  · contradiction

theorem once {seen : List Context} {c : Context} {msg : Term}
    (ok : (receive seen c msg).2 = true) (later : List Context)
    (kept : (receive seen c msg).1 ⊆ later) (retry : Term) :
    receive later c retry = (later,false) := by
  have used : c ∈ later := by
    apply kept
    unfold receive at *
    split <;> simp_all
  simp [receive,used]

-- The network can reproduce genuine traffic. Freshness is a separate check.
theorem replayPossible {n : Network} {c : Context} (sent : c ∈ n.sent) :
    Derives n (.pair (packet c) (packet c)) := .pair (.observed sent) (.observed sent)

-- Negative control. Releasing even one copy to an adversary-held key opens it.
theorem leakedRecipient {n : Network} {c : Context} (sent : c ∈ n.sent)
    (wrong : c.reader ≠ n.reader) : Derives n (.data c.version) :=
  .decrypt (.inspect (.observed sent)) (.otherReader wrong)

end Vaults.Exchange
