import Vaults.Agility
import Vaults.Rounds

namespace Vaults.Deployment

-- The trusted service binds the exact committed digest to a sequence.
-- Digest equality models matching bytes. The backing store may lose any blob.
structure Head where
  sequence : Nat
  digest : Nat
deriving DecidableEq

def resume (anchor : Option Head) (disk : Head) : Bool :=
  decide (anchor = some disk ∧ 0 < disk.sequence)

theorem exactRestore {a : Option Head} {d : Head} (h : resume a d = true) :
    a = some d ∧ 0 < d.sequence := of_decide_eq_true h

theorem lostAnchor (d : Head) : resume none d = false := by simp [resume]

-- Only publish the new pointer after a durable write and successful CAS.
-- A lost reply after CAS requires reading the authoritative pointer again.
def commit (live expected : Head) (digest : Nat) (durable : Bool) : Head :=
  if durable ∧ live = expected ∧ live.sequence < Counters.limit then
    ⟨live.sequence+1,digest⟩
  else live

theorem interrupted (a expected : Head) (d : Nat) :
    commit a expected d false = a := by simp [commit]

theorem singleWinner {a expected : Head} {d : Nat} {ok : Bool}
    (won : commit a expected d ok ≠ a) (other : Nat) :
    commit (commit a expected d ok) expected other true = commit a expected d ok := by
  unfold commit at won
  split at won
  · rename_i h
    obtain ⟨rfl,rfl,lt⟩ := h
    simp [commit,lt,won]
  · contradiction

theorem noOlderResume (a expected disk : Head) (d : Nat) (ok : Bool)
    (stale : disk.sequence < a.sequence) :
    resume (some (commit a expected d ok)) disk = false := by
  have h : a.sequence ≤ (commit a expected d ok).sequence := by
    unfold commit
    split <;> simp
  have ne : commit a expected d ok ≠ disk := by
    intro eq
    rw [eq] at h
    omega
  simp [resume,ne]

-- A signature authenticates the complete report. A trusted host supplies
-- the exact installation and assessed dependencies, separately from the signer.
structure Target where
  owner : Nat
  vault : Nat
  suite : Nat
  provider : Nat
  build : Nat
  generation : Nat
  active : List Agility.Path
deriving DecidableEq

structure Report where
  target : Target
  protectedPaths : List Agility.Path
  absent : List Agility.Path
  start : Nat
  expiry : Nat
  authenticated : Bool

def accepts (t : Target) (now : Nat) (r : Report) : Bool :=
  r.authenticated && decide (r.target = t ∧ r.start ≤ now ∧ now < r.expiry) &&
    Agility.paths.all (fun p => decide ((p ∈ r.protectedPaths ↔ p ∈ t.active) ∧
      (p ∈ r.absent ↔ p ∉ t.active)))

theorem liveReview {t : Target} {now : Nat} {r : Report} (h : accepts t now r = true) :
    r.authenticated = true ∧ r.target = t ∧ r.start ≤ now ∧ now < r.expiry := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.1

theorem noMissingPath {t : Target} {now : Nat} {r : Report} (h : accepts t now r = true)
    (p : Agility.Path) :
    (p ∈ r.protectedPaths ↔ p ∈ t.active) ∧ (p ∈ r.absent ↔ p ∉ t.active) := by
  simp only [accepts,Bool.and_eq_true] at h
  exact of_decide_eq_true (List.all_eq_true.mp h.2 p (by cases p <;> decide))

-- The authenticated roster fixes who owns slots in a round. Each member keeps
-- its own queue. A missing submission becomes an empty load, which the round
-- fills entirely with cover. A signature has fixed length.
def bytes (b : Rounds.Budget) (t : Rounds.Tick) (roster : List Nat)
    (queues : Nat → Rounds.Queue) (submitted : Nat → Option Rounds.Queue) (signature : Nat) : Nat :=
  roster.foldr (fun m n => (Rounds.round b t (queues m) ((submitted m).getD ⟨0,0⟩)).2.bytes + n)
    signature

theorem fixedPublication (b : Rounds.Budget) (t : Rounds.Tick) (roster : List Nat)
    (queues : Nat → Rounds.Queue) (submitted : Nat → Option Rounds.Queue) (signature : Nat) :
    bytes b t roster queues submitted signature =
      roster.length * ((b.ordinary + b.recovery) * b.width) + signature := by
  induction roster with
  | nil => simp [bytes]
  | cons x xs ih =>
    simp only [bytes,List.foldr_cons,List.length_cons,Nat.succ_mul] at *
    rw [ih]
    simp only [Rounds.round,Sync.fixedSize]
    omega

-- Who submitted, and what each member had queued, never changes the length.
theorem missingIsCover (b : Rounds.Budget) (t : Rounds.Tick) (roster : List Nat)
    (q r : Nat → Rounds.Queue) (present absent : Nat → Option Rounds.Queue) (signature : Nat) :
    bytes b t roster q present signature = bytes b t roster r absent signature := by
  rw [fixedPublication, fixedPublication]

end Vaults.Deployment
