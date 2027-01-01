import Vaults.Maintenance

namespace Vaults.Continuity
open CloudVault Deployment Maintenance

-- One independently protected, serialized owner record. Epoch is the
-- authorization barrier for all clients, approvals and pointer writers.
-- Services can be separate. Their durable publication must refine this CAS.
inductive Profile where
  | off
  | personal
  | dual
  | trustees (members : List Nat) (required : Nat)
deriving DecidableEq

structure Anchor where
  domain : Workspaces.Domain
  vault : Nat
  head : Head
  pointer : Nat
  epoch : Nat
  serial : Nat
  profile : Profile
  root : Nat        -- commitment, never plaintext
  credential : Nat  -- independent verification key or signed dealing descriptor digest
  retired : List Nat
  writers : List Nat
  blocked : List Nat
  storage : Policy
  frozen : Bool
  inventoryVersion : Nat
deriving DecidableEq

structure State where
  anchor : Anchor
  baseline : Baseline

-- Every signature is over the full plan. Epoch + 1 is the unique next move
-- number. A move preserves the head. A rotation publishes a resealed graph.
inductive Action where
  | move
  | changeStorage
  | enroll (sponsor device : Nat)
  | remove (sponsor device : Nat)
  | acceptLoss (lost replaced : List Nat)
  | reconcile
  | recover (device root credential : Nat)
  | rotate (device root credential : Nat) (keep : List Nat)
  | setRecovery (device : Nat) (profile : Profile) (credential : Nat)
  -- The flag says whether the lost key is the owner's. `Approvers` models
  -- the key list itself.
  | replaceApprover (device : Nat) (ownerKey : Bool)
deriving DecidableEq

structure Plan where
  expected : Anchor
  action : Action
  destination : Nat
  storage : Policy
  digest : Nat
  expires : Nat
deriving DecidableEq

-- Values here come from independent trusted verifiers. An absent signature
-- cannot be manufactured by an application. Each signer has a distinct role.
structure Evidence where
  plan : Plan
  owner : Bool := false
  codeKey : Option Nat := none
  independent : Bool := false
  -- The independent signature came from a key other than the owner's.
  separate : Bool := false
  -- A membership or independent key signed. It is neither the lost key nor
  -- the owner's.
  otherApprover : Bool := false
  votes : List Nat := []
  checkedDealing : Option Nat := none
  replacementConfirmed : Bool := false
  relocationApproved : Bool := false
  -- These statements cover this exact plan and are verified out of band.
  resolution : Option Head := none
  initiator : Option Nat := none
  cosigner : Option Nat := none
  membershipApproved : Bool := false
  lossApproved : Bool := false
  -- Explicit consent to keep fewer copies than the live policy requires.
  fewerCopies : Bool := false
  possession : Bool := false
  -- Terminal handoff at the old service or an independent emergency fence.
  terminal : Bool := false
  emergency : Bool := false

def authorized (a : Anchor) (e : Evidence) : Bool :=
  match a.profile with
  | .off => false
  | .personal => e.codeKey == some a.credential
  | .dual => e.codeKey == some a.credential && e.independent
  | .trustees members count =>
    let votes := Admission.distinct (e.votes.filter (· ∈ members))
    decide (2 ≤ count ∧ count ≤ votes.length ∧ e.checkedDealing = some a.credential)

-- All-device recovery accepts only a new key. Owner-led rotation may retain
-- one surviving writer. The old root and recovery authority are both retired.
abbrev Fresh (a : Anchor) (e : Evidence) (device root key : Nat) : Prop :=
  device ≠ 0 ∧ root ≠ 0 ∧ key ≠ 0 ∧ root ≠ key ∧
  root ∉ a.root :: a.credential :: a.retired ∧
  key ∉ a.root :: a.credential :: a.retired ∧
  e.replacementConfirmed = true ∧ a.serial < Counters.limit ∧
  a.head.sequence + 1 < Counters.limit ∧ e.plan.digest ≠ a.head.digest

-- The retained device initiates rotation. It cannot approve itself.
def rotationApproval (a : Anchor) (e : Evidence) (device : Nat) : Bool :=
  authorized a e || e.cosigner.any fun other =>
    decide (other ≠ 0 ∧ other ≠ device ∧ other ∈ a.writers ∧ other ∉ a.blocked)

def resolved (a : Anchor) (e : Evidence) : Bool :=
  e.emergency && e.resolution == some a.head

def sameProviders (a : Anchor) (p : Plan) : Bool :=
  p.destination == a.pointer && p.storage == a.storage

-- Membership approval is independent of the sponsor and the joining key.
-- A stolen session cannot enroll its own second signer. Removal leaves a
-- different, live sponsor and permanently blocks the removed key.
def membership (a : Anchor) (e : Evidence) (sponsor device : Nat) : Bool :=
  decide (a.frozen = false ∧ e.owner = true ∧ e.membershipApproved = true ∧
    e.initiator = some sponsor ∧ sameProviders a e.plan = true ∧ e.plan.digest ≠ a.head.digest ∧
    a.head.sequence + 1 < Counters.limit ∧ sponsor ≠ 0 ∧ sponsor ∈ a.writers ∧
    sponsor ∉ a.blocked ∧ sponsor ≠ device ∧ device ≠ 0 ∧ device ∉ a.blocked)

-- Redirecting data needs approval beyond the owner flag. Keeping fewer copies
-- needs its own consent, whether the change is planned or part of recovery.
def relocation (a : Anchor) (e : Evidence) : Bool :=
  e.relocationApproved &&
    (decide (a.storage.copiesNeeded ≤ e.plan.storage.copiesNeeded) || e.fewerCopies)

-- A live writer reseals the remaining data. Approval of the named losses is
-- independent of that writer. `LossOnly` limits what may disappear.
def lossApproval (a : Anchor) (e : Evidence) : Bool :=
  !a.frozen && e.owner && e.lossApproved && sameProviders a e.plan &&
    e.initiator.any (fun w => decide (w ∈ a.writers ∧ w ∉ a.blocked)) &&
    decide (e.plan.digest ≠ a.head.digest ∧ a.head.sequence + 1 < Counters.limit)

-- Recovery can replace every device, so one stolen key or device must not
-- install it. A vault that already has recovery also needs the current
-- authority. Otherwise a stolen owner key could swap the credential.
def recoveryApproval (a : Anchor) (e : Evidence) (device : Nat) : Bool :=
  if a.profile = .off then
    (e.independent && e.separate) || e.cosigner.any fun other =>
      decide (other ≠ 0 ∧ other ≠ device ∧ other ∈ a.writers ∧ other ∉ a.blocked)
  else authorized a e

def wellFormed : Profile → Bool
  | .trustees members count => decide (2 ≤ count ∧ count ≤ (Admission.distinct members).length)
  | _ => true

abbrev NewRecovery (a : Anchor) (e : Evidence) (device : Nat) (profile : Profile) (key : Nat) : Prop :=
  device ∈ a.writers ∧ device ∉ a.blocked ∧ e.initiator = some device ∧
  e.plan.digest = a.head.digest ∧ (a.profile ≠ .off ∨ profile ≠ .off) ∧
  wellFormed profile = true ∧ (profile = .off ∨ e.possession = true) ∧
  e.replacementConfirmed = true ∧ key ≠ 0 ∧ key ∉ a.root :: a.credential :: a.retired ∧
  a.serial < Counters.limit

-- The owner names every device that stays. A rotation never adds one.
abbrev Kept (a : Anchor) (device : Nat) (keep : List Nat) : Prop :=
  device ∈ keep ∧ keep.Nodup ∧ ∀ x ∈ keep, x ∈ a.writers ∧ x ∉ a.blocked

def replacement (a : Anchor) (e : Evidence) (ownerKey : Bool) : Bool :=
  if ownerKey then authorized a e && e.otherApprover
  else e.owner && (e.otherApprover || authorized a e)

def right (a : Anchor) (e : Evidence) : Bool :=
  match e.plan.action with
  | .move => e.owner && !a.frozen && e.plan.destination != a.pointer &&
      e.plan.digest == a.head.digest && e.plan.storage == a.storage
  | .changeStorage => e.owner && !a.frozen && e.plan.destination == a.pointer &&
      e.plan.digest == a.head.digest && e.plan.storage != a.storage && relocation a e
  | .acceptLoss _ _ => lossApproval a e
  | .enroll sponsor device =>
    membership a e sponsor device && e.possession && decide (device ∉ a.writers)
  | .remove sponsor device =>
    membership a e sponsor device && decide (device ∈ a.writers)
  | .reconcile => e.owner && a.frozen && resolved a e &&
      e.plan.digest == a.head.digest && sameProviders a e.plan
  | .recover device root key =>
    (!a.frozen || resolved a e) && authorized a e && decide (device ∉ a.writers ∧ device ∉ a.blocked ∧
      ((e.plan.destination = a.pointer ∧ e.plan.storage = a.storage) ∨
        relocation a e = true) ∧ Fresh a e device root key)
  | .rotate device root key keep =>
    !a.frozen && e.owner && e.initiator == some device && sameProviders a e.plan && rotationApproval a e device &&
      decide (Kept a device keep ∧ Fresh a e device root key)
  | .setRecovery device profile key =>
    !a.frozen && e.owner && sameProviders a e.plan && recoveryApproval a e device &&
      decide (NewRecovery a e device profile key)
  | .replaceApprover device ownerKey =>
    !a.frozen && sameProviders a e.plan && e.plan.digest == a.head.digest && e.possession &&
      e.initiator == some device && replacement a e ownerKey &&
      decide (device ∈ a.writers ∧ device ∉ a.blocked)

-- CURRENT is a protected input from the shared authority, never a fallback
-- to local cache. If it cannot be consulted all commits stop.
abbrev Guard (a : Anchor) (e : Evidence) (current : Option Anchor) (now : Nat) : Prop :=
  current = some a ∧ e.plan.expected = a ∧ a.epoch < Counters.limit ∧
  now < e.plan.expires ∧ e.plan.destination ≠ 0 ∧
  (e.plan.destination = a.pointer ∨ e.terminal = true ∨ e.emergency = true) ∧ right a e = true

def advance (a : Anchor) (p : Plan) : Anchor :=
  let moved := {a with epoch := a.epoch + 1, pointer := p.destination, storage := p.storage, frozen := false}
  match p.action with
  | .move | .changeStorage | .reconcile | .replaceApprover .. => moved
  | .acceptLoss _ _ => {moved with head := ⟨a.head.sequence + 1,p.digest⟩}
  | .enroll _ d =>
    {moved with writers := d :: a.writers, head := ⟨a.head.sequence + 1,p.digest⟩}
  | .remove _ d =>
    { moved with
      writers := a.writers.filter (· != d)
      blocked := d :: a.blocked
      head := ⟨a.head.sequence + 1,p.digest⟩ }
  | .rotate _ r k keep =>
    { moved with
      serial := a.serial + 1
      writers := keep
      blocked := a.writers.filter (· ∉ keep) ++ a.blocked
      root := r
      credential := k
      retired := a.root :: a.credential :: a.retired
      head := ⟨a.head.sequence + 1,p.digest⟩ }
  | .recover d r k =>
    { moved with
      serial := a.serial + 1
      writers := [d]
      blocked := (a.writers.filter (· != d)) ++ a.blocked
      root := r
      credential := k
      retired := a.root :: a.credential :: a.retired
      head := ⟨a.head.sequence + 1,p.digest⟩ }
  | .setRecovery _ profile key =>
    { moved with
      serial := a.serial + 1
      profile := profile
      credential := key
      retired := a.credential :: a.retired }

-- A fault before the atomic store changes nothing. A lost reply after it
-- never restores the old record. Re-read the independently protected anchor.
inductive Boundary where
  | before | acknowledged | lost
deriving DecidableEq

structure Candidate (B : Type) where
  evidence : Evidence
  graph : Manifest
  store : Storage B
  now : Nat
  -- Recovery inputs are separate from the new graph and its destination.
  -- The client supplies the old boxes it checked, including any backup reads.
  source : Storage B
  checkedBoxes : List Nat

variable {B : Type}

-- A box counts as lost only when no listed provider returns a valid copy.
-- `replaced` may name only boxes on a path to a loss, such as the book that
-- linked to it. Every other box must stay in the new graph. An unreachable
-- provider looks the same as a loss here, so confirm the loss first.
abbrev LossOnly (s : State) (c : Candidate B) (lost replaced : List Nat) : Prop :=
  lost ≠ [] ∧ (∀ d ∈ lost, d ∈ s.baseline.graph.inventory ∧ copies c.store d = []) ∧
  (∀ d ∈ replaced, ∃ y ∈ s.baseline.graph.children d, y ∈ lost ∨ y ∈ replaced) ∧
  ∀ d ∈ s.baseline.graph.inventory, d ∈ c.graph.inventory ∨ d ∈ lost ∨ d ∈ replaced

-- The trusted baseline supplies the old edges. A list chosen from the new
-- vault could hide a missing file. Unreachable historical boxes are optional.
abbrev CompleteSource (s : State) (c : Candidate B) : Prop :=
  s.baseline.graph.root = s.anchor.head.digest ∧
  Durable {s.baseline.graph with inventory := c.checkedBoxes} c.source 1

def lossRule (s : State) (c : Candidate B) : Action → Prop
  | .acceptLoss lost replaced => LossOnly s c lost replaced
  | .recover .. => CompleteSource s c
  | _ => True

instance (s : State) (c : Candidate B) (a : Action) : Decidable (lossRule s c a) := by
  cases a <;> unfold lossRule <;> infer_instance

abbrev Publishable (s : State) (current : Option Anchor) (c : Candidate B) : Prop :=
  Guard s.anchor c.evidence current c.now ∧ s.baseline.clock ≤ c.now ∧
  c.graph.root = c.evidence.plan.digest ∧ Full c.graph c.evidence.plan.storage c.store ∧
  lossRule s c c.evidence.plan.action

def publish (s : State) (current : Option Anchor) (c : Candidate B) (cut : Boundary) : State :=
  if cut ≠ .before ∧ Publishable s current c then
    ⟨advance s.anchor c.evidence.plan, c.graph, c.evidence.plan.storage, c.now, c.now, false⟩
  else s

def conflict (s : State) : State := {s with anchor.frozen := true}

-- Run inside the owner's serialization boundary. Pin retained and staged
-- boxes, publish this checkpoint first, then delete only the approved list
-- while excluding concurrent references. A late cleanup cannot reuse a head.
def cleanup (s : State) (current : Option Anchor) (pins drop : List Nat) : Option State :=
  if current = some s.anchor ∧ s.anchor.frozen = false ∧
      s.anchor.inventoryVersion < Counters.limit ∧
      s.baseline.graph.root = s.anchor.head.digest ∧ s.baseline.policy = s.anchor.storage then
    (compact s.baseline pins drop).map fun b =>
      ⟨{s.anchor with inventoryVersion := s.anchor.inventoryVersion + 1}, b⟩
  else none

-- A verified writer signs the exact live anchor and fresh root. Ordinary
-- writes and moves use the same authority. No disconnected branch can commit.
structure Write where
  expected : Anchor
  signer : Nat
  signedDigest : Nat
  valid : Bool

abbrev CanWrite (a : Anchor) (current : Option Anchor) (w : Write) (d : Delta) : Prop :=
  current = some a ∧ w.expected = a ∧ w.valid = true ∧ w.signer ∈ a.writers ∧
  w.signer ∉ a.blocked ∧ a.frozen = false ∧ w.signedDigest = d.root ∧ a.head.sequence < Counters.limit

def write (s : State) (current : Option Anchor) (w : Write) (d : Delta)
    (now : Nat) (store : Storage B) : Option State :=
  if CanWrite s.anchor current w d ∧ s.baseline.policy = s.anchor.storage ∧
    s.baseline.graph.root = s.anchor.head.digest then
    (incremental s.baseline now store d).map fun next =>
      ⟨{s.anchor with head := ⟨s.anchor.head.sequence + 1, d.root⟩}, next⟩
  else none

variable {s t : State} {current : Option Anchor} {c : Candidate B} {cut : Boundary}

theorem advanced (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch) :
    Publishable s current c ∧ (publish s current c cut).anchor.epoch = s.anchor.epoch + 1 ∧
    (publish s current c cut).anchor = advance s.anchor c.evidence.plan := by
  unfold publish at *
  split at won
  · rename_i h
    rw [if_pos h]
    exact ⟨h.2, by cases eq : c.evidence.plan.action <;> simp [advance,eq], rfl⟩
  · contradiction

theorem noWitness (s : State) (c : Candidate B) (cut : Boundary) :
    publish s none c cut = s := by simp [publish, Publishable, Guard]

theorem beforeStore (s : State) (current : Option Anchor) (c : Candidate B) :
    publish s current c .before = s := by simp [publish]

theorem lostReply (s : State) (current : Option Anchor) (c : Candidate B) :
    publish s current c .lost = publish s current c .acknowledged := by simp [publish]

theorem fullCheck (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch) :
    Durable c.graph c.store c.evidence.plan.storage.copiesNeeded :=
  (advanced won).1.2.2.2.1.2.2

-- Both an exact replay and a competing move signed for the same initial
-- state fail. This includes delayed requests following an unknown outcome.
theorem oneWinner (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (other : Candidate B) (same : other.evidence.plan.expected = c.evidence.plan.expected)
    (witness : Option Anchor) (later : Boundary) :
    publish (publish s current c cut) witness other later = publish s current c cut := by
  have eq := (advanced won).1.1.2.1
  generalize p : publish s current c cut = next at *
  unfold publish
  apply if_neg
  intro h
  have bad : s.anchor = next.anchor := eq.symm.trans (same.symm.trans h.2.1.2.1)
  exact won (congrArg Anchor.epoch bad.symm)

theorem staleBranch (different : current ≠ some s.anchor) (c : Candidate B) (cut : Boundary) :
    publish s current c cut = s := by
  apply if_neg
  exact fun h => different h.2.1.1

theorem needsFence (changed : c.evidence.plan.destination ≠ s.anchor.pointer)
    (noTerminal : c.evidence.terminal = false)
    (noEmergency : c.evidence.emergency = false) :
    publish s current c cut = s := by
  apply if_neg
  intro h
  have fence := h.2.1.2.2.2.2.2.1
  simp [changed, noTerminal, noEmergency] at fence

theorem frozenRequiresResolution (frozen : s.anchor.frozen = true)
    (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch) :
    (c.evidence.plan.action = .reconcile ∨
      ∃ d r k, c.evidence.plan.action = .recover d r k) ∧
    c.evidence.emergency = true ∧ c.evidence.resolution = some s.anchor.head := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  cases eq : c.evidence.plan.action <;>
    simp [right,eq,frozen,membership,lossApproval,resolved] at h ⊢ <;> grind

theorem recovery (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} (act : c.evidence.plan.action = .recover device root key) :
    authorized s.anchor c.evidence = true ∧ Fresh s.anchor c.evidence device root key ∧
    (publish s current c cut).anchor.writers = [device] ∧
    (publish s current c cut).anchor.credential = key ∧
    (publish s current c cut).anchor.serial = s.anchor.serial + 1 ∧
    s.anchor.credential ∈ (publish s current c cut).anchor.retired ∧
    ∀ d, Reachable s.baseline.graph d → 1 ≤ (copies c.source d).length := by
  obtain ⟨valid, _, eq⟩ := advanced won
  have h := valid.1.2.2.2.2.2.2
  have source : CompleteSource s c := by
    simpa [act, lossRule] using valid.2.2.2.2
  simp [right,act] at h
  rw [eq]
  refine ⟨h.1.2, by simpa [Fresh] using h.2.2.2.2, by simp [advance, act],
    by simp [advance, act], by simp [advance, act], by simp [advance, act], ?_⟩
  intro d path
  apply source.2.2.2 d
  induction path with
  | root => exact source.2.2.1.1
  | child _ edge ih => exact source.2.2.1.2 _ ih _ edge

theorem revokeOld (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} (act : c.evidence.plan.action = .recover device root key)
    (id : Nat) (old : id ∈ s.anchor.writers) :
    id ∉ (publish s current c cut).anchor.writers := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act] at h
  rw [(recovery won act).2.2.1, List.mem_singleton]
  exact fun eq => h.2.1 (eq ▸ old)

theorem rotateConfirmed (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} {keep : List Nat}
    (act : c.evidence.plan.action = .rotate device root key keep) :
    Fresh s.anchor c.evidence device root key ∧
    (publish s current c cut).anchor.credential = key ∧
    (publish s current c cut).anchor.writers = keep ∧ Kept s.anchor device keep := by
  obtain ⟨valid, _, eq⟩ := advanced won
  have h := valid.1.2.2.2.2.2.2
  simp [right, act] at h
  rw [eq]
  exact ⟨by simpa [Fresh] using h.2.2, by simp [advance, act], by simp [advance, act],
    by simpa [Kept] using h.2.1⟩

-- A device left off the list, such as a stolen one, is blocked for good.
theorem rotateDrops (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} {keep : List Nat}
    (act : c.evidence.plan.action = .rotate device root key keep)
    {id : Nat} (old : id ∈ s.anchor.writers) (dropped : id ∉ keep) :
    id ∉ (publish s current c cut).anchor.writers ∧
    id ∈ (publish s current c cut).anchor.blocked := by
  rw [(advanced won).2.2]
  simp [advance, act, old, dropped]

theorem noRedirection (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} (act : c.evidence.plan.action = .recover device root key)
    (no : c.evidence.relocationApproved = false) :
    (publish s current c cut).anchor.pointer = s.anchor.pointer ∧
    (publish s current c cut).anchor.storage = s.anchor.storage := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act,relocation,no] at h
  rw [(advanced won).2.2]
  simpa [advance,act] using h.2.2.2.1

theorem publishedState (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch) :
    (publish s current c cut).baseline =
      ⟨c.graph, c.evidence.plan.storage, c.now, c.now, false⟩ := by
  unfold publish at *
  split at won
  · rename_i h; rw [if_pos h]
  · contradiction

variable {w : Write} {d : Delta} {now : Nat} {store : Storage B}

theorem written (ok : write s current w d now store = some t) :
    CanWrite s.anchor current w d ∧ incremental s.baseline now store d = some t.baseline ∧
    t.anchor = {s.anchor with head := ⟨s.anchor.head.sequence + 1,d.root⟩} := by
  unfold write at ok
  split at ok
  · rename_i h
    obtain ⟨b, inc, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1, inc, rfl⟩
  · contradiction

theorem frozenWrite (s : State) (current : Option Anchor) (w : Write) (d : Delta)
    (now : Nat) (store : Storage B) : write (conflict s) current w d now store = none := by
  simp [write, CanWrite, conflict]

theorem staleWriter (stale : current ≠ some s.anchor) :
    write s current w d now store = none := by simp [write, CanWrite, stale]

theorem writeDurable {before : Storage B}
    (was : Durable s.baseline.graph before s.baseline.policy.copiesNeeded)
    (kept : ∀ x ∈ s.baseline.graph.inventory, ∀ id ∈ copies before x, id ∈ copies store x)
    (ok : write s current w d now store = some t) :
    Durable t.baseline.graph store t.baseline.policy.copiesNeeded :=
  incrementalDurable was kept (written ok).2.1

-- Recovery leaves enough counter space for a subsequent ordinary write.
-- A signed, ready delta from the replacement succeeds at the new anchor.
theorem writableAfterRecovery (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} (act : c.evidence.plan.action = .recover device root key)
    (ready : Ready (publish s current c cut).baseline now store d) :
    let out := publish s current c cut
    (write out (some out.anchor) ⟨out.anchor, device, d.root, true⟩ d now store).isSome = true := by
  have h := (recovery won act).2.1
  have room : s.anchor.head.sequence + 1 < Counters.limit := h.2.2.2.2.2.2.2.2.1
  have rootEq := (advanced won).1.2.2.1
  simp only [write, incremental, if_pos ready]
  rw [publishedState won, (advanced won).2.2]
  have valid := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act] at valid
  simp [CanWrite, advance, act, room, rootEq,valid.2.2.1]

theorem cleaned {pins drop : List Nat} (ok : cleanup s current pins drop = some t) :
    current = some s.anchor ∧ compact s.baseline pins drop = some t.baseline ∧
    t.anchor = {s.anchor with inventoryVersion := s.anchor.inventoryVersion + 1} := by
  unfold cleanup at ok
  split at ok
  · rename_i h
    obtain ⟨b, done, rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1, done, rfl⟩
  · contradiction

theorem noStaleCleanup {pins drop : List Nat} (ok : cleanup s current pins drop = some t)
    (newPins newDrop : List Nat) : cleanup s (some t.anchor) newPins newDrop = none := by
  have diff : t.anchor ≠ s.anchor := by
    intro eq
    have bad := congrArg Anchor.inventoryVersion eq
    rw [(cleaned ok).2.2] at bad
    simp at bad
  simp [cleanup,diff]

-- A later successful publication can never return to an earlier epoch.
-- Audits and loss reports keep the anchor unchanged. A write advances the
-- head sequence without changing the epoch.
inductive History (start : Anchor) : Anchor → Prop where
  | initial : History start start
  | control {s : State} {B : Type} (current : Option Anchor) (c : Candidate B) (cut : Boundary) :
      History start s.anchor → History start (publish s current c cut).anchor
  | data {s t : State} {B : Type} {current : Option Anchor} {w : Write} {d : Delta}
      {now : Nat} {store : Storage B} :
      History start s.anchor → write s current w d now store = some t → History start t.anchor
  | pruneInventory {s t : State} {current : Option Anchor} {pins drop : List Nat} :
      History start s.anchor → cleanup s current pins drop = some t → History start t.anchor
  | freeze {s : State} : History start s.anchor → History start (conflict s).anchor

theorem epochMonotone {a b : Anchor} (hist : History a b) : a.epoch ≤ b.epoch := by
  induction hist with
  | initial => exact Nat.le_refl _
  | @control s _ cur change fault _ ih =>
    by_cases eq : (publish s cur change fault).anchor.epoch = s.anchor.epoch
    · rwa [eq]
    rw [(advanced eq).2.1]
    exact Nat.le_succ_of_le ih
  | data _ ok ih => rw [(written ok).2.2]; exact ih
  | pruneInventory _ ok ih => rw [(cleaned ok).2.2]; exact ih
  | freeze _ ih => exact ih

theorem oldPlanStaysSpent (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (later : History (publish s current c cut).anchor t.anchor)
    (witness : Option Anchor) (fault : Boundary) :
    publish t witness c fault = t := by
  have bound := epochMonotone later
  rw [(advanced won).2.1] at bound
  unfold publish
  apply if_neg
  intro h
  have eq := (advanced won).1.1.2.1.symm.trans h.2.1.2.1
  rw [eq] at bound
  omega

theorem oldCodeRejected (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} (act : c.evidence.plan.action = .recover device root key)
    (profile : s.anchor.profile = .personal ∨ s.anchor.profile = .dual)
    (e : Evidence) (old : e.codeKey = some s.anchor.credential) :
    authorized (publish s current c cut).anchor e = false := by
  have fresh := (recovery won act).2.1
  have diff : s.anchor.credential ≠ key := by
    intro eq
    exact fresh.2.2.2.2.2.1 (by simp [eq])
  rw [(advanced won).2.2]
  rcases profile with h|h <;> simp [authorized, advance, act, h, old, diff]

theorem moved (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (act : c.evidence.plan.action = .move) :
    (publish s current c cut).anchor.pointer = c.evidence.plan.destination ∧
    (publish s current c cut).anchor.head = s.anchor.head ∧
    (publish s current c cut).anchor.epoch = s.anchor.epoch + 1 ∧
    c.evidence.owner = true ∧ (c.evidence.terminal = true ∨ c.evidence.emergency = true) := by
  obtain ⟨h, _, eq⟩ := advanced won
  have proof := h.1.2.2.2.2.2.2
  simp [right,act] at proof
  rw [eq]
  exact ⟨by simp [advance,act], by simp [advance,act], by simp [advance,act],
    proof.1.1.1.1, (h.1.2.2.2.2.2.1).resolve_left proof.1.1.2⟩

-- The adapter supplies the current epoch, never the caller's claimed one.
theorem invalidated (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (p : Standing) (use : Scope) (now : Nat) (old : p.scope.barrier = s.anchor.epoch) :
    permits p now {use with barrier := (publish s current c cut).anchor.epoch} = false := by
  apply recoveryEnds
  simp [old, (advanced won).2.1]

theorem rotationIndependent (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device root key : Nat} {keep : List Nat}
    (act : c.evidence.plan.action = .rotate device root key keep) :
    c.evidence.initiator = some device ∧
    (authorized s.anchor c.evidence = true ∨ ∃ other, c.evidence.cosigner = some other ∧
        other ≠ device ∧ other ∈ s.anchor.writers ∧ other ∉ s.anchor.blocked) := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act] at h
  refine ⟨h.1.1.1.2, ?_⟩
  have good := h.1.2
  cases eq : c.evidence.cosigner <;> simp [rotationApproval,eq] at good ⊢ <;> grind

theorem storageOnly (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (act : c.evidence.plan.action = .changeStorage) :
    let a := (publish s current c cut).anchor
    a.pointer = s.anchor.pointer ∧ a.head = s.anchor.head ∧ a.writers = s.anchor.writers ∧
    a.storage = c.evidence.plan.storage ∧ a.storage ≠ s.anchor.storage ∧
    c.evidence.relocationApproved = true ∧
    (s.anchor.storage.copiesNeeded ≤ a.storage.copiesNeeded ∨ c.evidence.fewerCopies = true) := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act,relocation] at h
  rw [(advanced won).2.2]
  simp [advance,act]
  grind

-- An accepted loss names every box that disappears. The named losses had no
-- surviving copy, and device and provider lists stay the same.
theorem lossAccepted (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {lost replaced : List Nat} (act : c.evidence.plan.action = .acceptLoss lost replaced) :
    c.evidence.owner = true ∧ c.evidence.lossApproved = true ∧
    LossOnly s c lost replaced ∧
    (publish s current c cut).anchor.writers = s.anchor.writers ∧
    (publish s current c cut).anchor.storage = s.anchor.storage ∧
    (publish s current c cut).baseline.degraded = false := by
  obtain ⟨valid, _, eq⟩ := advanced won
  have h := valid.1.2.2.2.2.2.2
  have only := valid.2.2.2.2
  simp [right,act,lossApproval,sameProviders] at h
  rw [act] at only
  rw [publishedState won, eq]
  refine ⟨by grind, by grind, only, by simp [advance,act], ?_, rfl⟩
  simp [advance,act]
  grind

-- A box with any verified copy left cannot be written off.
theorem survivorKept (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {lost replaced : List Nat} (act : c.evidence.plan.action = .acceptLoss lost replaced)
    {x : Nat} (alive : copies c.store x ≠ []) : x ∉ lost :=
  fun mem => alive ((lossAccepted won act).2.2.1.2.1 x mem).2

theorem pointerOnly (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (act : c.evidence.plan.action = .move) :
    (publish s current c cut).anchor.storage = s.anchor.storage := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act] at h
  rw [(advanced won).2.2]
  simp [advance,act,h.2]

theorem enrolled (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {sponsor device : Nat} (act : c.evidence.plan.action = .enroll sponsor device) :
    sponsor ∈ s.anchor.writers ∧ device ∉ s.anchor.blocked ∧ device ∉ s.anchor.writers ∧
    c.evidence.membershipApproved = true ∧ c.evidence.possession = true ∧
    (publish s current c cut).anchor.writers = device :: s.anchor.writers := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act,membership] at h
  rw [(advanced won).2.2]
  simp [advance,act]
  grind

theorem removed (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {sponsor device : Nat} (act : c.evidence.plan.action = .remove sponsor device) :
    let a := (publish s current c cut).anchor
    device ∉ a.writers ∧ device ∈ a.blocked ∧ sponsor ∈ a.writers ∧
    c.evidence.membershipApproved = true := by
  have h := (advanced won).1.1.2.2.2.2.2.2
  simp [right,act,membership] at h
  rw [(advanced won).2.2]
  simp [advance,act]
  grind

theorem recoveryChanged (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device key : Nat} {profile : Profile}
    (act : c.evidence.plan.action = .setRecovery device profile key) :
    let a := (publish s current c cut).anchor
    c.evidence.owner = true ∧ recoveryApproval s.anchor c.evidence device = true ∧
    NewRecovery s.anchor c.evidence device profile key ∧
    a.profile = profile ∧ a.credential = key ∧ s.anchor.credential ∈ a.retired ∧
    a.root = s.anchor.root ∧ a.head = s.anchor.head ∧ a.writers = s.anchor.writers ∧
    a.blocked = s.anchor.blocked ∧ a.pointer = s.anchor.pointer ∧ a.storage = s.anchor.storage := by
  obtain ⟨valid, _, eq⟩ := advanced won
  have h := valid.1.2.2.2.2.2.2
  simp only [right, act, Bool.and_eq_true, decide_eq_true_eq] at h
  have same := h.1.1.2
  simp only [sameProviders, Bool.and_eq_true, beq_iff_eq] at same
  rw [eq]
  exact ⟨h.1.1.1.2, h.1.2, h.2, by simp [advance, act, same.1, same.2]⟩

-- One device and the owner key together still cannot add recovery.
theorem recoveryNeedsTwo {device key : Nat} {profile : Profile}
    (act : c.evidence.plan.action = .setRecovery device profile key)
    (off : s.anchor.profile = .off)
    (oneKey : c.evidence.independent = false ∨ c.evidence.separate = false)
    (oneDevice : ∀ other, c.evidence.cosigner = some other →
      other = device ∨ other ∉ s.anchor.writers ∨ other ∈ s.anchor.blocked) :
    (publish s current c cut).anchor.epoch = s.anchor.epoch := by
  apply Classical.byContradiction
  intro won
  have h := (recoveryChanged won act).2.1
  cases eq : c.evidence.cosigner <;> simp [recoveryApproval, off, eq] at h <;> grind

-- Once recovery exists, changing it takes the authority it replaces.
theorem recoveryNeedsCurrent (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device key : Nat} {profile : Profile}
    (act : c.evidence.plan.action = .setRecovery device profile key)
    (on : s.anchor.profile ≠ .off) : authorized s.anchor c.evidence = true := by
  have h := (recoveryChanged won act).2.1
  simpa [recoveryApproval, on] using h

theorem profileFixed (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    (other : ∀ d p k, c.evidence.plan.action ≠ .setRecovery d p k) :
    (publish s current c cut).anchor.profile = s.anchor.profile := by
  rw [(advanced won).2.2]
  cases eq : c.evidence.plan.action <;> first
    | exact absurd eq (other _ _ _)
    | simp [advance, eq]

theorem offRefusesRecovery (off : s.anchor.profile = .off) {device root key : Nat}
    (act : c.evidence.plan.action = .recover device root key) :
    (publish s current c cut).anchor.epoch = s.anchor.epoch := by
  apply Classical.byContradiction
  intro won
  have h := (recovery won act).1
  simp [authorized, off] at h

theorem replacedCodeRejected (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device key : Nat} {profile : Profile}
    (act : c.evidence.plan.action = .setRecovery device profile key)
    (kind : profile = .personal ∨ profile = .dual)
    (e : Evidence) (old : e.codeKey = some s.anchor.credential) :
    authorized (publish s current c cut).anchor e = false := by
  have h := recoveryChanged won act
  have fresh := h.2.2.1.2.2.2.2.2.2.2.2.2.1
  have diff : s.anchor.credential ≠ key := fun eq => fresh (by simp [eq])
  rcases kind with k | k <;> simp [authorized, h.2.2.2.1, h.2.2.2.2.1, k, old, diff]

theorem approverReplaced (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device : Nat} {ownerKey : Bool}
    (act : c.evidence.plan.action = .replaceApprover device ownerKey) :
    s.anchor.frozen = false ∧ c.evidence.possession = true ∧
    device ∈ s.anchor.writers ∧ device ∉ s.anchor.blocked ∧
    replacement s.anchor c.evidence ownerKey = true ∧
    (publish s current c cut).anchor = {s.anchor with epoch := s.anchor.epoch + 1} := by
  obtain ⟨valid, _, eq⟩ := advanced won
  have h := valid.1.2.2.2.2.2.2
  simp [right, act, sameProviders] at h
  rw [eq]
  obtain ⟨⟨⟨⟨⟨⟨live, dest, store⟩, _⟩, own⟩, _⟩, ok⟩, member⟩ := h
  refine ⟨live, own, member.1, member.2, ok, ?_⟩
  simp [advance, act, dest, store, ← live]

-- The owner key never replaces another approval key by itself.
theorem ownerAloneCannotReplace {device : Nat} {ownerKey : Bool}
    (act : c.evidence.plan.action = .replaceApprover device ownerKey)
    (noOther : c.evidence.otherApprover = false) (noCode : authorized s.anchor c.evidence = false) :
    (publish s current c cut).anchor.epoch = s.anchor.epoch := by
  apply Classical.byContradiction
  intro won
  have h := (approverReplaced won act).2.2.2.2.1
  cases ownerKey <;> simp [replacement, noOther, noCode] at h

theorem lostOwnerNeedsRecovery (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch)
    {device : Nat} (act : c.evidence.plan.action = .replaceApprover device true) :
    authorized s.anchor c.evidence = true ∧ c.evidence.otherApprover = true := by
  simpa [replacement] using (approverReplaced won act).2.2.2.2.1

-- Adding, removing and changing providers cannot resurrect a blocked key.
theorem blockedForever {a b : Anchor} {id : Nat} (hist : History a b) (bad : id ∈ a.blocked) :
    id ∈ b.blocked := by
  induction hist with
  | initial => exact bad
  | @control s _ cur next fault _ ih =>
    unfold publish
    split
    · cases eq : next.evidence.plan.action <;> simp [advance,eq,ih]
    · exact ih
  | data _ ok ih => rw [(written ok).2.2]; exact ih
  | pruneInventory _ ok ih => rw [(cleaned ok).2.2]; exact ih
  | freeze _ ih => exact ih

end Vaults.Continuity
