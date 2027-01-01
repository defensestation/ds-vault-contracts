import Vaults.Unlock
open Vaults.Unlock

-- Worst cases for one setup. Locker 1 is ordinary. Locker 2 has an extra lock.
def vault : Setup := ⟨[10, 11], [(1, false), (2, true)], [2], []⟩

-- Stolen phone whose chip is fully broken, plus one half of the recovery kit.
example : ¬ Knows [.chip 10, .chip 11, .half true] (locks vault) .root :=
  rootSafe (by simp) (.inl (by simp)) (by simp [vault]) ⟨false, by simp⟩
-- Password seen by someone who has no device, plus the other half.
example : ¬ Knows [.password, .half false] (locks vault) .root :=
  rootSafe (by simp) (.inr (by simp)) (by simp [vault]) ⟨true, by simp⟩
-- A removed device's chip does not count once the device is not enrolled.
example : ¬ Knows [.password, .chip 99] (locks vault) .root :=
  rootSafe (by simp) (.inr (by simp [vault])) (by simp [vault]) ⟨true, by simp⟩
-- Everything leaked except the extra secret and one half of its kit.
example : ¬ Knows [.root, .password, .chip 10, .chip 11, .half true, .half false, .locker 1,
    .lockHalf 2 true] (locks vault) (.locker 2) :=
  extraLockHolds (by simp [vault]) (by simp) (.inr ⟨false, by simp⟩) (by simp)
-- The whole lock kit, found by someone who has only one half of the root kit.
example : ¬ Knows [.lockHalf 2 true, .lockHalf 2 false, .half true] (locks vault) (.locker 2) :=
  lockKitNeedsRoot (rootSafe (by simp) (.inl (by simp)) (by simp [vault]) ⟨false, by simp⟩) (by simp)
-- Every device and the security key are lost. All four halves bring it back.
example : Knows [.half true, .half false, .lockHalf 2 true, .lockHalf 2 false] (locks vault)
    (.locker 2) :=
  lockKitOpens (by simp [vault]) (by simp [vault]) (kitOpens (by simp) (by simp)) (by simp) (by simp)

-- Negative controls. These attacks succeed and the papers must say so.
example : Knows [.password, .chip 10] (locks vault) .root :=
  ownerOpens (d := 10) (by simp [vault]) (by simp) (by simp)
example : Knows [.half true, .half false] (locks vault) .root := kitOpens (by simp) (by simp)
example : Knows [.root] (locks vault) (.locker 1) := ordinaryExposed (by simp [vault]) (by simp)

-- The same vault after the owner turned on a fingerprint on device 10.
def withTouch : Setup := {vault with direct := [10]}
-- A stolen phone whose chip is broken now opens the root without the password.
example : Knows [.chip 10] (locks withTouch) .root :=
  directOpens (d := 10) (by simp [withTouch]) (by simp)
-- The password alone still opens nothing, and neither does the other device.
example : ¬ Knows [.password] (locks withTouch) .root :=
  rootSafe (by simp) (.inr (by simp)) (by simp) ⟨true, by simp⟩
example : ¬ Knows [.chip 11] (locks withTouch) .root :=
  rootSafe (by simp) (.inl (by simp)) (by simp [withTouch]) ⟨true, by simp⟩

def old : Holder := ⟨⟨1, 100⟩, 5⟩
def new : Build := ⟨2, 200⟩
def good : Install := ⟨⟨1, 100⟩, 5, new, [(1, new), (2, new)], [(8, new, 5)], 7⟩
example : install old good = ⟨new, 6⟩ := by decide
example : install old { good with approvals := [] } = old := by decide
example : install old { good with approvals := [(7, new, 5)] } = old := by decide       -- approves itself
example : install old { good with approvals := [(8, new, 4)] } = old := by decide       -- old approval
example : install old { good with approvals := [(8, ⟨2, 201⟩, 5)] } = old := by decide  -- other build
example : install old { good with rebuilt := [(1, new)] } = old := by decide            -- one builder
example : install old { good with rebuilt := [(1, new), (1, new)] } = old := by decide  -- same builder twice
example : install old { good with rebuilt := [(1, new), (2, ⟨2, 201⟩)] } = old := by decide
example : install old { good with serial := 4 } = old := by decide
