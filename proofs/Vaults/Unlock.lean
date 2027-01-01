import Vaults.Counters

namespace Vaults.Unlock

-- Ideal keys. Guessing a weak password is modeled as leaking it. A leak of
-- `chip d` means the attacker can use or copy device d's unlocking secret.
inductive Key where
  | password
  | chip (device : Nat)
  | half (first : Bool)
  | lockHalf (locker : Nat) (first : Bool)
  | root
  | extra (locker : Nat)
  | locker (id : Nat)
deriving DecidableEq

-- A lock opens only with every key it needs.
structure Lock where
  needs : List Key
  gives : Key

inductive Knows (leaks : List Key) (locks : List Lock) : Key → Prop where
  | leaked {k} (h : k ∈ leaks) : Knows leaks locks k
  | opened {l} (member : l ∈ locks) (all : ∀ k ∈ l.needs, Knows leaks locks k) :
      Knows leaks locks l.gives

-- If no protected key leaks and each lock giving one needs another protected
-- key, none can be learned.
theorem closed {leaks : List Key} {locks : List Lock} (secret : Key → Prop)
    (clean : ∀ k ∈ leaks, ¬ secret k)
    (guard : ∀ l ∈ locks, secret l.gives → ∃ k ∈ l.needs, secret k)
    {k : Key} (known : Knows leaks locks k) : ¬ secret k := by
  induction known with
  | leaked h => exact clean _ h
  | opened member _ ih =>
    intro bad
    obtain ⟨k, needed, hidden⟩ := guard _ member bad
    exact ih k needed hidden

structure Setup where
  devices : List Nat
  lockers : List (Nat × Bool) -- the flag marks an extra lock
  kits : List Nat := []       -- extra locks with a printed backup
  -- Devices that also open the root without the password, by a fingerprint or
  -- a security key. This is unlock method 2 in the format.
  direct : List Nat := []

def device (d : Nat) : Lock := ⟨[.password, .chip d], .root⟩
def quick (d : Nat) : Lock := ⟨[.chip d], .root⟩
def kit : Lock := ⟨[.half true, .half false], .root⟩
-- A lock kit rebuilds one extra secret, never the root or the locker itself.
def lockKit (n : Nat) : Lock := ⟨[.lockHalf n true, .lockHalf n false], .extra n⟩
def lockerLock (x : Nat × Bool) : Lock :=
  ⟨if x.2 then [.root, .extra x.1] else [.root], .locker x.1⟩

def locks (s : Setup) : List Lock :=
  kit :: (s.devices.map device ++ s.lockers.map lockerLock ++ s.kits.map lockKit ++ s.direct.map quick)

theorem ownerOpens {s : Setup} {leaks : List Key} {d : Nat} (enrolled : d ∈ s.devices)
    (password : .password ∈ leaks) (chip : .chip d ∈ leaks) :
    Knows leaks (locks s) .root := by
  apply Knows.opened (l := device d) (by simp [locks]; grind)
  simp only [device, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl)
  · exact .leaked password
  · exact .leaked chip

-- With a device-only box, that device's secret is enough. The password adds
-- nothing there, so what guards the chip or key is the only protection.
theorem directOpens {s : Setup} {leaks : List Key} {d : Nat} (on : d ∈ s.direct)
    (chip : .chip d ∈ leaks) : Knows leaks (locks s) .root := by
  apply Knows.opened (l := quick d) (by simp [locks]; grind)
  simp only [quick, List.mem_singleton]
  rintro k rfl
  exact .leaked chip

-- The attacker may hold the password, or every chip, and one kit half. No
-- chip with a device-only box may leak, even if the password is safe.
theorem rootSafe {s : Setup} {leaks : List Key} (root : .root ∉ leaks)
    (device : .password ∉ leaks ∨ ∀ d ∈ s.devices, .chip d ∉ leaks)
    (direct : ∀ d ∈ s.direct, .chip d ∉ leaks)
    (kit : ∃ b, .half b ∉ leaks) : ¬ Knows leaks (locks s) .root := by
  intro known
  refine closed (fun k => k = .root ∨ (k ∉ leaks ∧
    (k = .password ∨ (∃ d, k = .chip d) ∨ ∃ b, k = .half b))) ?_ ?_ known (.inl rfl)
  · grind
  · intro l member
    simp only [locks, List.mem_cons, List.mem_append, List.mem_map] at member
    rcases member with rfl | ((⟨d, hd, rfl⟩ | ⟨x, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨d, hd, rfl⟩
    · intro _
      obtain ⟨b, hb⟩ := kit
      exact ⟨.half b, by cases b <;> simp [Unlock.kit], by simp [hb]⟩
    · intro _
      rcases device with h | h
      · exact ⟨.password, by simp [Unlock.device], by simp [h]⟩
      · exact ⟨.chip d, by simp [Unlock.device], by simp [h d hd]⟩
    · simp [lockerLock]
    · simp [lockKit]
    · intro _
      exact ⟨.chip d, by simp [quick], by simp [direct d hd]⟩

-- The recovery kit deliberately bypasses the password and every device.
theorem kitOpens {s : Setup} {leaks : List Key} (a : .half true ∈ leaks)
    (b : .half false ∈ leaks) : Knows leaks (locks s) .root := by
  apply Knows.opened (l := kit) (by simp [locks])
  simp only [kit, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl)
  · exact .leaked a
  · exact .leaked b

-- A leaked root opens every ordinary locker.
theorem ordinaryExposed {s : Setup} {leaks : List Key} {n : Nat}
    (ordinary : (n, false) ∈ s.lockers) (root : .root ∈ leaks) :
    Knows leaks (locks s) (.locker n) := by
  apply Knows.opened (l := lockerLock (n, false))
  · simp only [locks, List.mem_cons, List.mem_append, List.mem_map]
    exact .inr (.inl (.inl (.inr ⟨_, ordinary, rfl⟩)))
  · simp only [lockerLock, Bool.false_eq_true, if_false, List.mem_singleton]
    rintro k rfl
    exact .leaked root

-- An extra lock holds even if the root and every other key have leaked,
-- including one half of its own kit.
theorem extraLockHolds {s : Setup} {leaks : List Key} {n : Nat}
    (always : (n, false) ∉ s.lockers) (extra : .extra n ∉ leaks)
    (kit : n ∉ s.kits ∨ ∃ b, .lockHalf n b ∉ leaks) (copy : .locker n ∉ leaks) : ¬ Knows leaks (locks s) (.locker n) := by
  intro known
  refine closed (fun k => k = .locker n ∨ k = .extra n ∨
    (k ∉ leaks ∧ ∃ b, k = .lockHalf n b)) ?_ ?_ known (.inl rfl)
  · grind
  · intro l member
    simp only [locks, List.mem_cons, List.mem_append, List.mem_map] at member
    rcases member with rfl | ((⟨d, _, rfl⟩ | ⟨⟨m, flag⟩, hx, rfl⟩) | ⟨m, hm, rfl⟩) | ⟨d, _, rfl⟩
    · simp [Unlock.kit]
    · simp [device]
    · cases flag
      · simp only [lockerLock, Key.locker.injEq, reduceCtorEq, exists_false, and_false, or_false]
        rintro rfl
        exact absurd hx always
      · simp only [lockerLock, Key.locker.injEq, reduceCtorEq, exists_false, and_false, or_false]
        rintro rfl
        exact ⟨.extra m, by simp, .inr (.inl rfl)⟩
    · intro bad
      have eq : m = n := by simpa [lockKit] using bad
      subst eq
      rcases kit with none | ⟨b, hb⟩
      · exact absurd hm none
      · exact ⟨.lockHalf m b, by cases b <;> simp [lockKit], .inr (.inr ⟨hb, b, rfl⟩)⟩
    · simp [quick]

-- Losing the security key or password is survivable: the root and both halves
-- of the lock kit open the locker.
theorem lockKitOpens {s : Setup} {leaks : List Key} {n : Nat}
    (extra : (n, true) ∈ s.lockers) (made : n ∈ s.kits) (root : Knows leaks (locks s) .root)
    (a : .lockHalf n true ∈ leaks) (b : .lockHalf n false ∈ leaks) :
    Knows leaks (locks s) (.locker n) := by
  have secret : Knows leaks (locks s) (.extra n) := by
    apply Knows.opened (l := lockKit n) (by simp [locks]; grind)
    simp only [lockKit, List.mem_cons, List.not_mem_nil, or_false]
    rintro k (rfl | rfl)
    · exact .leaked a
    · exact .leaked b
  apply Knows.opened (l := lockerLock (n, true)) (by simp [locks]; grind)
  simp only [lockerLock, if_true, List.mem_cons, List.not_mem_nil, or_false]
  rintro k (rfl | rfl)
  · exact root
  · exact secret

-- Whoever finds only the lock kit opens nothing, because every locker needs
-- the root as well.
theorem lockKitNeedsRoot {s : Setup} {leaks : List Key} {n : Nat}
    (noRoot : ¬ Knows leaks (locks s) .root) (copy : .locker n ∉ leaks) :
    ¬ Knows leaks (locks s) (.locker n) := by
  intro known
  generalize eq : Key.locker n = k at known
  cases known with
  | leaked h => exact copy (eq ▸ h)
  | @opened l member all =>
    simp only [locks, List.mem_cons, List.mem_append, List.mem_map] at member
    rcases member with rfl | ((⟨d, _, rfl⟩ | ⟨⟨m, flag⟩, _, rfl⟩) | ⟨m, _, rfl⟩) | ⟨d, _, rfl⟩
    · simp [Unlock.kit] at eq
    · simp [device] at eq
    · exact noRoot (all .root (by cases flag <;> simp [lockerLock]))
    · simp [lockKit] at eq
    · simp [quick] at eq

-- One uniform pad splits a 256-bit root into two halves.
def split (root pad : BitVec 256) : BitVec 256 × BitVec 256 := (pad, root ^^^ pad)
def join (x : BitVec 256 × BitVec 256) : BitVec 256 := x.2 ^^^ x.1

theorem rejoin (root pad : BitVec 256) : join (split root pad) = root := by
  simp [join, split, BitVec.xor_assoc]

-- For any masked half seen, every root is explained by exactly one pad.
theorem halfHidesRoot (seen root : BitVec 256) :
    ∃ pad, (split root pad).2 = seen ∧ ∀ other, (split root other).2 = seen → other = pad := by
  refine ⟨root ^^^ seen, ?_, ?_⟩
  · simp [split, ← BitVec.xor_assoc]
  · rintro other rfl
    simp [split, ← BitVec.xor_assoc]

-- Reusing a pad for two roots reveals how they differ.
theorem reuseLeaks (a b pad : BitVec 256) :
    (split a pad).2 ^^^ (split b pad).2 = a ^^^ b := by
  simp only [split]
  ext i
  simp
  grind

-- Installing a key holder. Digests name the exact specification and build.
structure Build where
  spec : Nat
  code : Nat
deriving DecidableEq

structure Holder where
  installed : Build
  serial : Nat
deriving DecidableEq

structure Install where
  expected : Build
  serial : Nat
  next : Build
  rebuilt : List (Nat × Build)  -- independent builders and their results
  approvals : List (Nat × Build × Nat)  -- approver, exact build and serial
  requester : Nat

def Ready (h : Holder) (r : Install) : Prop :=
  r.expected = h.installed ∧ r.serial = h.serial ∧
  (∃ a ∈ r.rebuilt, ∃ b ∈ r.rebuilt, a.1 ≠ b.1 ∧ a.2 = r.next ∧ b.2 = r.next) ∧
  ∃ v ∈ r.approvals, v.1 ≠ r.requester ∧ v.2 = (r.next, h.serial)

instance (h r) : Decidable (Ready h r) := by unfold Ready; infer_instance

def install (h : Holder) (r : Install) : Holder :=
  if Ready h r then ⟨r.next, h.serial + 1⟩ else h

theorem noSilentUpdate {h : Holder} {r : Install}
    (changed : (install h r).installed ≠ h.installed) :
    (install h r).installed = r.next ∧
    (∃ a ∈ r.rebuilt, ∃ b ∈ r.rebuilt, a.1 ≠ b.1 ∧ a.2 = r.next ∧ b.2 = r.next) ∧
    ∃ v ∈ r.approvals, v.1 ≠ r.requester ∧ v.2 = (r.next, h.serial) := by
  by_cases ok : Ready h r
  · rw [show install h r = ⟨r.next, h.serial + 1⟩ from if_pos ok]
    exact ⟨rfl, ok.2.2⟩
  · exact absurd (by rw [show install h r = h from if_neg ok]) changed

theorem oneApprovalOneInstall {h : Holder} {r : Install} (ok : Ready h r) :
    install (install h r) r = install h r := by
  have stale : ¬ Ready (install h r) r := by
    intro again
    have a := again.2.1
    have b := ok.2.1
    simp [install, ok] at a
    omega
  exact if_neg stale

end Vaults.Unlock
