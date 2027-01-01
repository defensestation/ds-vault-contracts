namespace Vaults.Release

-- The integers represent identities and measurements. Signature validity is
-- an input from a verifier for this exact manifest, role and current pins.
structure Manifest where
  scope : Nat
  digest : Nat
  sequence : Nat
  epoch : Nat
  expires : Int
deriving DecidableEq

structure Policy where
  scope : Nat
  epoch : Nat
  floor : Nat
  active : Manifest
  now : Int
  trustedPublisher : Nat
  requiredReviewer : Option Nat

structure Evidence where
  measured : Nat
  publisher : Nat
  reviewer : Nat
  published : Bool
  reviewed : Bool

def eligible (s : Policy) (r : Manifest) (e : Evidence) : Prop :=
  r.scope = s.scope ∧ r.digest = e.measured ∧ r.epoch = s.epoch ∧
  s.active.sequence < r.sequence ∧ s.floor ≤ r.sequence ∧ s.now < r.expires ∧
  e.publisher = s.trustedPublisher ∧ e.published = true ∧
  (s.requiredReviewer = none ∨ (s.requiredReviewer = some e.reviewer ∧
    e.publisher ≠ e.reviewer ∧ e.reviewed = true))

instance (s : Policy) (r : Manifest) (e : Evidence) : Decidable (eligible s r e) := by
  unfold eligible
  infer_instance

-- The owner can raise the floor, replace pins or activate a different build
-- during a probe. Commit against the live policy and newly checked evidence.
def promote (before live : Policy) (r : Manifest) (pre post : Evidence) (healthy : Bool) :
    Policy × Bool :=
  if eligible before r pre ∧ healthy = true ∧ eligible live r post then
    ({live with active := r}, true)
  else (live, false)

def current (s : Policy) : Prop :=
  s.floor ≤ s.active.sequence ∧ s.active.epoch = s.epoch ∧ s.now < s.active.expires

variable {before live : Policy} {r : Manifest} {pre post : Evidence} {healthy : Bool}

theorem commitGuard (ok : (promote before live r pre post healthy).2 = true) :
    eligible before r pre ∧ healthy = true ∧ eligible live r post := by
  unfold promote at ok
  split at ok
  · assumption
  · contradiction

theorem publisherAndLocalReview (ok : (promote before live r pre post healthy).2 = true) :
    post.publisher = live.trustedPublisher ∧ post.published = true ∧
    ∀ reviewer, live.requiredReviewer = some reviewer →
      post.reviewer = reviewer ∧ post.publisher ≠ reviewer ∧ post.reviewed = true := by
  obtain ⟨_, _, _, _, _, _, signatures⟩ := (commitGuard ok).2.2
  refine ⟨signatures.1, signatures.2.1, ?_⟩
  intro reviewer required
  have review := signatures.2.2
  rw [required] at review
  simp at review
  obtain ⟨rfl, different, verified⟩ := review
  exact ⟨rfl, different, verified⟩

theorem activationIsFresh (ok : (promote before live r pre post healthy).2 = true) :
    live.active.sequence < r.sequence ∧ current {live with active := r} := by
  obtain ⟨_, _, epoch, newer, floor, expiry, _⟩ := (commitGuard ok).2.2
  exact ⟨newer, floor, epoch, expiry⟩

theorem noCommit (bad : ¬ eligible live r post) :
    promote before live r pre post healthy = (live, false) := by
  simp [promote, bad]

theorem raisedFloor (h : r.sequence < live.floor) :
    promote before live r pre post healthy = (live, false) := by
  apply noCommit
  intro ok
  exact (Nat.not_le.mpr h) ok.2.2.2.2.1

theorem changedEpoch (preOK : eligible before r pre) (h : before.epoch ≠ live.epoch) :
    promote before live r pre post healthy = (live, false) := by
  apply noCommit
  intro ok
  exact h (preOK.2.2.1.symm.trans ok.2.2.1)

theorem failedProbe (before live : Policy) (r : Manifest) (pre post : Evidence) :
    promote before live r pre post false = (live, false) := by
  simp [promote]

theorem noRollback (before live : Policy) (r : Manifest) (pre post : Evidence)
    (healthy : Bool) :
    live.active.sequence ≤ (promote before live r pre post healthy).1.active.sequence := by
  unfold promote
  split
  · rename_i h
    exact Nat.le_of_lt h.2.2.2.2.2.1
  · exact Nat.le_refl _

-- Separate from software promotion. The current and staged tips identify
-- verified snapshots. The caller supplies only authenticated owner consent
-- and the results of checking the migration protocol and existing policy.
structure Snapshot where
  vault : Nat
  tip : Nat
  format : Nat
deriving DecidableEq

structure Migration where
  source : Snapshot
  target : Snapshot
  releaseDigest : Nat
deriving DecidableEq

def commitMigration (live : Snapshot) (plan : Migration) (consent : Option Migration)
    (protocolOK policyOK stagedOK : Bool) : Snapshot × Bool :=
  if live = plan.source ∧ consent = some plan ∧ live.vault = plan.target.vault ∧
      live.format ≠ plan.target.format ∧ protocolOK = true ∧ policyOK = true ∧ stagedOK = true then
    (plan.target, true)
  else (live, false)

theorem exactConsent {live plan consent protocolOK policyOK stagedOK}
    (ok : (commitMigration live plan consent protocolOK policyOK stagedOK).2 = true) :
    live = plan.source ∧ consent = some plan ∧ live.vault = plan.target.vault ∧
    live.format ≠ plan.target.format ∧ protocolOK = true ∧ policyOK = true ∧ stagedOK = true := by
  unfold commitMigration at ok
  split at ok
  · assumption
  · contradiction

theorem migrationKeepsSource {live plan consent protocolOK policyOK stagedOK}
    (bad : (commitMigration live plan consent protocolOK policyOK stagedOK).2 = false) :
    (commitMigration live plan consent protocolOK policyOK stagedOK).1 = live := by
  unfold commitMigration at *
  split at bad
  · contradiction
  · rename_i h
    simp [h]

end Vaults.Release
