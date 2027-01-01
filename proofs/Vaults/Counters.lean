namespace Vaults.Counters

-- The mathematical model uses Nat. Persistent adapters must refine each
-- counter increment with this partial operation, never modular arithmetic.
def limit : Nat := 2^64 - 1

def advance (n : Nat) : Option Nat :=
  if n < limit then some (n + 1) else none

theorem monotone {n m : Nat} (h : advance n = some m) : n < m ∧ m ≤ limit := by
  unfold advance at h
  split at h
  · rename_i room
    have eq : n + 1 = m := Option.some.inj h
    rw [← eq]
    exact ⟨Nat.lt_succ_self n, room⟩
  · contradiction

theorem exhausted (n : Nat) (h : limit ≤ n) : advance n = none := by
  simp [advance, Nat.not_lt.mpr h]

theorem representable (n : Nat) (h : n < limit) :
    advance n = some (n + 1) := by
  simp [advance, h]

def advance64 (x : UInt64) : Option UInt64 :=
  if x.toNat < limit then some (x + 1) else none

theorem machineRefines (x : UInt64) :
    (advance64 x).map UInt64.toNat = advance x.toNat := by
  unfold advance64 advance
  split
  · rename_i h
    have bound : x.toNat + 1 < 2^64 := by unfold limit at h; omega
    simp only [Option.map_some, UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt bound]
  · rfl

theorem unguardedWrap : ((18446744073709551615 : UInt64) + 1).toNat = 0 := by decide

end Vaults.Counters
