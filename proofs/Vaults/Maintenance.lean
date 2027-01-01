import Vaults.CloudVault

namespace Vaults.Maintenance
open CloudVault Deployment

-- The protected baseline is created only by a full check or a successful
-- extension. The owner authenticates the graph and provides monotone time.
structure Policy where
  roster : List Nat
  copiesNeeded : Nat
  interval : Nat
  maxAge : Nat
deriving DecidableEq

abbrev Valid (p : Policy) : Prop :=
  0 < p.copiesNeeded ∧ p.copiesNeeded ≤ p.roster.length ∧ p.roster.Nodup ∧
  0 < p.interval ∧ p.interval ≤ p.maxAge

structure Baseline where
  graph : Manifest
  policy : Policy
  checkedAt : Nat
  clock : Nat
  degraded : Bool

inductive Health where
  | healthy | due | expired | degraded
deriving DecidableEq

def health (s : Baseline) (now : Nat) : Health :=
  if s.degraded then .degraded
  else if now < s.clock ∨ s.clock < s.checkedAt ∨ s.checkedAt + s.policy.maxAge ≤ now
    then .expired
  else if s.checkedAt + s.policy.interval ≤ now then .due else .healthy

-- Only a successful full scan may clear a loss report or renew the deadline.
def reportLoss (s : Baseline) : Baseline := {s with degraded := true}

variable {B : Type}

abbrev Full (m : Manifest) (p : Policy) (store : Storage B) : Prop :=
  Valid p ∧ store.roster = p.roster ∧ Durable m store p.copiesNeeded

def scan (s : Baseline) (now : Nat) (store : Storage B) : Baseline :=
  if s.clock ≤ now ∧ s.checkedAt ≤ now ∧ Full s.graph s.policy store then
    ⟨s.graph, s.policy, now, now, false⟩
  else reportLoss {s with clock := max s.clock now}

theorem scanSound {s : Baseline} {now : Nat} {store : Storage B}
    (ok : (scan s now store).degraded = false) :
    Full s.graph s.policy store ∧ (scan s now store).checkedAt = now := by
  unfold scan at *
  split at ok
  · rename_i h
    exact ⟨h.2.2, by rw [if_pos h]⟩
  · contradiction

theorem underReplicated {s : Baseline} {store : Storage B} (now : Nat) {d : Nat}
    (path : Reachable s.graph d)
    (missing : (copies store d).length < s.policy.copiesNeeded) :
    (scan s now store).degraded = true := by
  cases eq : (scan s now store).degraded with
  | true => rfl
  | false =>
    have ok := (scanSound eq).1.2.2
    exact False.elim (Nat.not_le.mpr missing (ok.2.2 d (listed ok.2.1 path)))

-- A proposed repair uses an existing verified source. This ideal copy step
-- assumes successful writes. Re-scan actual durable contents before clearing
-- the alarm, including after an interrupted or partially successful copy.
def rebuild (m : Manifest) (store : Storage B) : Storage B :=
  {store with read := fun id d =>
    if id ∈ store.roster ∧ d ∈ m.inventory then fetch store.hash (store.roster.map store.read) d
    else store.read id d}

theorem repairSource {m : Manifest} {store : Storage B} {id d : Nat} {b : B}
    (target : id ∈ store.roster) (item : d ∈ m.inventory)
    (wrote : (rebuild m store).read id d = some b) :
    store.hash b = d ∧ ∃ src ∈ store.roster, store.read src d = some b := by
  simp only [rebuild, if_pos (And.intro target item)] at wrote
  refine ⟨checked wrote, ?_⟩
  obtain ⟨reader, mem, found⟩ := List.exists_of_findSome?_eq_some wrote
  obtain ⟨src, inRoster, rfl⟩ := List.mem_map.mp mem
  exact ⟨src, inRoster, (Option.filter_eq_some_iff.mp found).1⟩

theorem restoredCopies {s : Baseline} {store : Storage B} {now : Nat}
    (ok : (scan s now (rebuild s.graph store)).degraded = false)
    {d : Nat} (path : Reachable s.graph d) :
    s.policy.copiesNeeded ≤ (copies (rebuild s.graph store) d).length := by
  have valid := (scanSound ok).1.2.2
  exact valid.2.2 d (listed valid.2.1 path)

structure Delta where
  root : Nat
  fresh : List Nat

-- Only fresh digests cause provider checks. Link membership is local.
abbrev Ready (s : Baseline) (now : Nat) (store : Storage B) (change : Delta) : Prop :=
  (health s now = .healthy ∨ health s now = .due) ∧
  Valid s.policy ∧ store.roster = s.policy.roster ∧
  change.root ∈ change.fresh ∧
  (∀ x ∈ change.fresh, ∀ y ∈ s.graph.children x, y ∈ change.fresh ++ s.graph.inventory) ∧
  ∀ d ∈ change.fresh, s.policy.copiesNeeded ≤ (copies store d).length

def incremental (s : Baseline) (now : Nat) (store : Storage B) (change : Delta) :
    Option Baseline :=
  if Ready s now store change then
    some {s with graph := extend s.graph change.root change.fresh, clock := now}
  else none

variable {s t : Baseline} {now : Nat} {change : Delta} {store : Storage B}

theorem accepted (ok : incremental s now store change = some t) :
    Ready s now store change ∧
    t = {s with graph := extend s.graph change.root change.fresh, clock := now} := by
  unfold incremental at ok
  split at ok
  · exact ⟨by assumption, (Option.some.inj ok).symm⟩
  · contradiction

theorem noRenewal (ok : incremental s now store change = some t) :
    t.checkedAt = s.checkedAt ∧ t.policy = s.policy ∧ s.clock ≤ now ∧
    now < s.checkedAt + s.policy.maxAge := by
  obtain ⟨⟨time, _⟩, rfl⟩ := accepted ok
  simp only [health] at time
  split at time <;> simp_all
  split at time <;> simp_all <;> omega

theorem blocked (bad : s.degraded = true ∨ s.checkedAt + s.policy.maxAge ≤ now) :
    incremental s now store change = none := by
  unfold incremental
  apply if_neg
  rintro ⟨time, _⟩
  rcases bad with h|h <;> simp [health, h] at time
  split at time <;> simp_all

theorem incrementalDurable {before : Storage B}
    (was : Durable s.graph before s.policy.copiesNeeded)
    (kept : ∀ d ∈ s.graph.inventory, ∀ id ∈ copies before d, id ∈ copies store d)
    (ok : incremental s now store change = some t) :
    Durable t.graph store t.policy.copiesNeeded := by
  obtain ⟨⟨_, _, _, head, links, copied⟩, rfl⟩ := accepted ok
  exact newBoxesOnly was kept head links copied

-- Logical provider check plan, excluding local link lookup, repair writes,
-- retries, transport and scheduling. Uniform read counts do not hide digests.
def probes (p : Policy) (ds : List Nat) : List (Nat × Nat) :=
  ds.flatMap fun d => p.roster.map fun id => (id,d)

theorem probeCount (p : Policy) (ds : List Nat) :
    (probes p ds).length = ds.length * p.roster.length := by
  induction ds with
  | nil => simp [probes]
  | cons d ds ih => simp [probes] at *; rw [ih, Nat.add_mul]; omega

theorem repairMayIdentifyItems (p : Policy) (id : Nat) (mem : id ∈ p.roster) {a b : Nat}
    (different : a ≠ b) : probes p [a] ≠ probes p [b] := by
  intro eq
  have h : (id,a) ∈ probes p [a] := by simp [probes, mem]
  rw [eq] at h
  simp [probes, Ne.symm different] at h

-- The owner proposes a discard list. Never trust a supplied replacement
-- graph: keep the authenticated root and child relation. Pins include all
-- protected retained and in-flight digests, including staged children.
def prune (m : Manifest) (drop : List Nat) : Manifest :=
  {m with inventory := m.inventory.filter (· ∉ drop)}

abbrev SafePrune (m : Manifest) (pins drop : List Nat) : Prop :=
  (∀ d ∈ drop, d ∈ m.inventory ∧ d ∉ pins) ∧ Closed (prune m drop)

def compact (s : Baseline) (pins drop : List Nat) : Option Baseline :=
  if SafePrune s.graph pins drop then some {s with graph := prune s.graph drop} else none

variable {pins drop : List Nat}

theorem compacted (ok : compact s pins drop = some t) :
    SafePrune s.graph pins drop ∧ t = {s with graph := prune s.graph drop} := by
  unfold compact at ok
  split at ok
  · exact ⟨by assumption, (Option.some.inj ok).symm⟩
  · contradiction

theorem keepsReachable (ok : compact s pins drop = some t)
    {d : Nat} (path : Reachable s.graph d) :
    d ∈ t.graph.inventory ∧ d ∉ drop := by
  obtain ⟨safe, rfl⟩ := compacted ok
  have kept : Reachable (prune s.graph drop) d := by
    induction path with
    | root => exact .root
    | child _ edge ih => exact .child ih edge
  have found := listed safe.2 kept
  exact ⟨found, of_decide_eq_true (List.mem_filter.mp found).2⟩

theorem keepsPins (ok : compact s pins drop = some t) {d : Nat} (pin : d ∈ pins) :
    d ∉ drop := fun mem => ((compacted ok).1.1 d mem).2 pin

theorem removesFromChecklist (ok : compact s pins drop = some t) {d : Nat} (del : d ∈ drop) :
    d ∉ t.graph.inventory := by
  rw [(compacted ok).2]
  simp [prune,del]

-- Abstract deletion is scoped to this vault's storage namespace.
def erase (store : Storage B) (drop : List Nat) : Storage B :=
  {store with read := fun provider d => if d ∈ drop then none else store.read provider d}

theorem cleanupDurable (ok : compact s pins drop = some t)
    (prior : Full s.graph s.policy store) :
    Full t.graph t.policy (erase store drop) := by
  obtain ⟨safe, rfl⟩ := compacted ok
  refine ⟨prior.1, prior.2.1, prior.2.2.1, safe.2, ?_⟩
  intro d hd
  obtain ⟨old, kept⟩ := List.mem_filter.mp hd
  have stay : d ∉ drop := of_decide_eq_true kept
  have eq : copies (erase store drop) d = copies store d := by
    simp only [copies,erase,if_neg stay]
    rfl
  change s.policy.copiesNeeded ≤ (copies (erase store drop) d).length
  rw [eq]
  exact prior.2.2.2.2 d old

theorem inspectionAfterCleanup (ok : compact s pins drop = some t)
    (prior : Full s.graph s.policy store) (clock : t.clock ≤ now) (time : t.checkedAt ≤ now) :
    (scan t now (erase store drop)).degraded = false := by
  rw [scan, if_pos ⟨clock,time,cleanupDurable ok prior⟩]

end Vaults.Maintenance
