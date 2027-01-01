import Vaults.Handover

namespace Vaults.Hybrid

-- Every sealed key goes to one device under two methods at once. The final
-- secret is derived from both results, so a reader needs both parts.
inductive Part where
  | mlkem
  | x25519
deriving DecidableEq

-- What a reader has: methods it can break outright, and private keys it holds.
structure Reader where
  broken : Part → Bool
  keys : Part → List Nat

def Reader.gets (r : Reader) (p : Part) (d : Nat) : Prop := r.broken p = true ∨ d ∈ r.keys p
def Reader.opens (r : Reader) (d : Nat) : Prop := ∀ p, r.gets p d

variable {r : Reader} {d : Nat}

-- One sound method is enough, whichever it is and whatever happens to the other.
theorem oneSoundPart (p : Part) (sound : r.broken p = false) (secret : d ∉ r.keys p) :
    ¬ r.opens d := by
  intro all
  cases all p with
  | inl h => simp [sound] at h
  | inr h => exact secret h

-- The device itself still opens what was sent to it.
theorem ownerOpens (both : ∀ p, d ∈ r.keys p) : r.opens d := fun p => .inr (both p)

-- Attack that succeeds: both methods broken, with no private key at all.
theorem bothBroken (all : ∀ p, r.broken p = true) : r.opens d := fun p => .inl (all p)

-- A device left out of a root change has the old root. While either method
-- holds, breaking the other still gives it no later root.
theorem removedStaysOut {kept : Nat → List Nat} {opened roots : List Nat} {n m : Nat} (p : Part)
    (sound : r.broken p = false) (secret : ∀ d ∈ kept n, d ∉ r.keys p)
    (able : ∀ d ∈ opened, r.opens d) (old : ∀ x ∈ roots, x ≤ n) (later : n < m) :
    ¬ Handover.Learns kept opened roots m :=
  Handover.droppedStaysOut old
    (fun d own listed => oneSoundPart p sound (secret d listed) (able d own)) later

-- The derivation also takes the whole message and the recipient's public key.
-- With no collisions, one secret belongs to one message and one recipient.
theorem boundToMessage {S M K D : Type} {derive : S → S → M → K → D}
    (unique : ∀ a b m k a' b' m' k', derive a b m k = derive a' b' m' k' →
      a = a' ∧ b = b' ∧ m = m' ∧ k = k')
    {a b a' b' : S} {m m' : M} {k k' : K} (eq : derive a b m k = derive a' b' m' k') :
    m = m' ∧ k = k' := (unique _ _ _ _ _ _ _ _ eq).2.2

-- Attack that succeeds when only the two secrets are combined: a broken method
-- that opens two different messages to one secret goes unnoticed.
theorem secretsAloneMiss {S M D : Type} (derive : S → S → D) (first second : M → S)
    {m m' : M} (other : first m = first m') (weak : second m = second m') :
    derive (first m) (second m) = derive (first m') (second m') := by rw [other, weak]

end Vaults.Hybrid
