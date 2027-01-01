import Vaults.Deployment

namespace Vaults.CloudVault
open Deployment

-- Model of the box store and register. Providers hold sealed blobs under
-- their digests. A separate authority holds the head. `Blob` and `Digest` are
-- abstract. Collision resistance appears as an explicit hypothesis.
variable {Blob Digest : Type} [DecidableEq Digest]

-- A provider may lose a blob or answer with anything.
abbrev Provider (Blob Digest : Type) := Digest → Option Blob

-- Ask each provider in turn and keep the first answer with the right digest.
def fetch (hash : Blob → Digest) (ps : List (Provider Blob Digest)) (d : Digest) : Option Blob :=
  ps.findSome? fun p => (p d).filter fun b => hash b = d

theorem checked {hash : Blob → Digest} {ps : List (Provider Blob Digest)} {d : Digest}
    {b : Blob} (ok : fetch hash ps d = some b) : hash b = d := by
  obtain ⟨p, _, h⟩ := List.exists_of_findSome?_eq_some ok
  simpa using (Option.filter_eq_some_iff.mp h).2

-- One provider with the true blob is enough, whatever the others return.
theorem coldStart {hash : Blob → Digest} (injective : ∀ x y, hash x = hash y → x = y)
    {ps : List (Provider Blob Digest)} {p : Provider Blob Digest} {b : Blob}
    (mem : p ∈ ps) (held : p (hash b) = some b) : fetch hash ps (hash b) = some b := by
  cases out : fetch hash ps (hash b) with
  | some x => rw [injective x b (checked out)]
  | none =>
    have := List.findSome?_eq_none_iff.mp out p mem
    simp [held] at this

-- The owner's authenticated view of the candidate graph. The host derives
-- children from each verified box, including the unchanged ones. A proposed
-- inventory is only a certificate of closure, never a source of edges.
structure Manifest where
  root : Nat
  inventory : List Nat
  children : Nat → List Nat

inductive Reachable (m : Manifest) : Nat → Prop where
  | root : Reachable m m.root
  | child {parent d : Nat} : Reachable m parent → d ∈ m.children parent → Reachable m d

abbrev Closed (m : Manifest) : Prop :=
  m.root ∈ m.inventory ∧ ∀ x ∈ m.inventory, ∀ y ∈ m.children x, y ∈ m.inventory

theorem listed {m : Manifest} {d : Nat} (closed : Closed m) (path : Reachable m d) :
    d ∈ m.inventory := by
  induction path with
  | root => exact closed.1
  | child _ edge ih => exact closed.2 _ ih _ edge

-- Snapshot of confirmed durable contents on the target roster. A provider
-- counts at most once per digest, only for a matching blob. Moving providers
-- or changing the required count uses the same check on the new roster.
structure Storage (B : Type) where
  roster : List Nat
  read : Nat → Provider B Nat
  hash : B → Nat

def copies (store : Storage Blob) (d : Nat) : List Nat :=
  Admission.distinct (store.roster.filter fun id =>
    ((store.read id d).filter fun b => store.hash b = d).isSome)

abbrev Durable (m : Manifest) (store : Storage Blob) (required : Nat) : Prop :=
  0 < required ∧ Closed m ∧ ∀ d ∈ m.inventory, required ≤ (copies store d).length

def save (live expected : Head) (m : Manifest) (required : Nat) (store : Storage Blob) : Head :=
  commit live expected m.root (decide (Durable m store required))

variable {live expected : Head} {m : Manifest} {store : Storage Blob} {required d : Nat}

theorem durableSave (done : save live expected m required store ≠ live) :
    Durable m store required := by
  apply Decidable.byContradiction
  intro bad
  simp [save, commit, bad] at done

theorem tooFewCopies (path : Reachable m d) (few : (copies store d).length < required) :
    save live expected m required store = live := by
  apply Decidable.byContradiction
  intro done
  have ok := durableSave done
  exact Nat.not_le.mpr few (ok.2.2 d (listed ok.2.1 path))

theorem fits (xs ys : List Nat) (unique : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    have u := List.nodup_cons.mp unique
    have mem := sub x (by simp)
    have rest := ih (ys.erase x) u.2 fun y hy =>
      (List.mem_erase_of_ne (by rintro rfl; exact u.1 hy)).mpr (sub y (by simp [hy]))
    have := List.length_erase_of_mem mem
    have := List.length_pos_of_mem mem
    simp only [List.length_cons]
    omega

-- Losing fewer providers than the copy count leaves a verified source for
-- every reachable digest. Different boxes can survive on different hosts.
def remaining (store : Storage Blob) (lost : List Nat) : List (Provider Blob Nat) :=
  (store.roster.filter fun id => id ∉ lost).map store.read

theorem survivesLoss {lost : List Nat} (done : save live expected m required store ≠ live)
    (few : lost.length < required) (path : Reachable m d) :
    ∃ b, fetch store.hash (remaining store lost) d = some b ∧ store.hash b = d := by
  have ok := durableSave done
  have enough := ok.2.2 d (listed ok.2.1 path)
  cases out : fetch store.hash (remaining store lost) d with
  | some b => exact ⟨b, rfl, checked out⟩
  | none =>
    have sub : ∀ id ∈ copies store d, id ∈ lost := by
      intro id mem
      obtain ⟨roster, present⟩ := List.mem_filter.mp ((Admission.distinctMembers id _).mp mem)
      by_cases gone : id ∈ lost
      · exact gone
      have kept : store.read id ∈ remaining store lost :=
        List.mem_map.mpr ⟨id, List.mem_filter.mpr ⟨roster, by simp [gone]⟩, rfl⟩
      have absent := List.findSome?_eq_none_iff.mp out _ kept
      simp [absent] at present
    have bound := fits (copies store d) lost (Admission.countedOnce _) sub
    omega

-- After one complete check, a later save confirms only its new boxes. A box's
-- children are fixed by its digest, so unchanged boxes keep their links. The
-- inventory may keep dropped boxes until cleanup walks the whole graph.
def extend (m : Manifest) (root : Nat) (fresh : List Nat) : Manifest :=
  ⟨root, fresh ++ m.inventory, m.children⟩

-- `kept` is the assumption that earlier confirmed copies are still there.
-- Nothing in a save tests it, so a deployment needs regular repair checks.
theorem newBoxesOnly {before after : Storage Blob} {root : Nat} {fresh : List Nat}
    (was : Durable m before required)
    (kept : ∀ d ∈ m.inventory, ∀ id ∈ copies before d, id ∈ copies after d)
    (head : root ∈ fresh)
    (links : ∀ x ∈ fresh, ∀ y ∈ m.children x, y ∈ fresh ++ m.inventory)
    (copied : ∀ d ∈ fresh, required ≤ (copies after d).length) :
    Durable (extend m root fresh) after required := by
  refine ⟨was.1, ⟨List.mem_append_left _ head, fun x hx y hy => ?_⟩, fun d hd => ?_⟩
  · rcases List.mem_append.mp hx with new | old
    · exact links x new y hy
    · exact List.mem_append_right _ (was.2.1.2 x old y hy)
  · rcases List.mem_append.mp hd with new | old
    · exact copied d new
    · exact Nat.le_trans (was.2.2 d old)
        (fits _ _ (Admission.countedOnce _) (kept d old))

-- A device remembers the newest head it accepted, also when the owner moves
-- the head to another authority.
def observe (seen offered : Head) : Option Head :=
  if seen.sequence < offered.sequence ∨ seen = offered then some offered else none

theorem noRollback {seen offered next : Head} (ok : observe seen offered = some next) :
    next = offered ∧ seen.sequence ≤ next.sequence := by
  unfold observe at ok
  split at ok
  · rename_i h
    cases ok
    exact ⟨rfl, h.elim Nat.le_of_lt fun eq => by simp [eq]⟩
  · contradiction

theorem splitNoticed {a b : Head} (same : a.sequence = b.sequence) (differ : a ≠ b) :
    observe a b = none := by
  simp [observe, same, differ]

-- Every key operation passes a gate that the owner runs next to the provider.
-- Takeover raises the generation in one step. A clock plays no part.
structure Gate where
  generation : Nat

def takeover (g : Gate) : Gate × Nat := (⟨g.generation + 1⟩, g.generation + 1)

def admits (g : Gate) (host : Nat) : Bool := decide (host = g.generation)

def later (g : Gate) : Nat → Gate
  | 0 => g
  | n + 1 => (takeover (later g n)).1

theorem current (g : Gate) : admits (takeover g).1 (takeover g).2 = true := by
  simp [admits, takeover]

-- A host that was paused before a takeover is refused when it wakes up.
theorem staleHostRefused (g : Gate) (host n : Nat) (was : admits g host = true) :
    admits (later (takeover g).1 n) host = false := by
  have same : host = g.generation := of_decide_eq_true was
  have up : g.generation < (later (takeover g).1 n).generation := by
    induction n with
    | zero => simp [later, takeover]
    | succ n ih => simp only [later, takeover] at *; omega
  simp only [admits, decide_eq_false_iff_not]
  omega

-- Limit. Stopping after a timeout relies on the old host noticing the time.
-- A paused host still believes its lease is valid.
def leaseOnly (hostClock lease : Nat) : Bool := decide (hostClock < lease)

theorem pausedHostActs : ∃ realTime hostClock lease,
    lease ≤ realTime ∧ leaseOnly hostClock lease = true := ⟨10, 0, 5, by decide⟩

-- A standing permission covers repeated use of one record by one activation
-- of one app. Any security revision, reactivation or owner barrier ends it.
inductive Operation where
  | repeatable (kind : Nat)
  | releaseSigning | exportValue | share | pair | changeKey
deriving DecidableEq

def repeatable : Operation → Bool
  | .repeatable _ => true
  | _ => false

structure Scope where
  app : Nat
  activation : Nat
  record : Nat
  security : Nat
  barrier : Nat
  action : Operation
deriving DecidableEq

structure Standing where
  scope : Scope
  expires : Nat

def permits (p : Standing) (now : Nat) (use : Scope) : Bool :=
  decide (use = p.scope ∧ now < p.expires) && repeatable use.action

theorem exactScope {p : Standing} {now : Nat} {use : Scope} (ok : permits p now use = true) :
    use = p.scope ∧ now < p.expires := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).1

theorem singleUseOnly (p : Standing) (now : Nat) (use : Scope)
    (restricted : repeatable use.action = false) : permits p now use = false := by
  simp [permits,restricted]

theorem securityEditEnds (p : Standing) (now : Nat) (use : Scope)
    (edited : p.scope.security < use.security) : permits p now use = false := by
  have : use ≠ p.scope := fun eq => by simp [eq] at edited
  simp [permits, this]

theorem recoveryEnds (p : Standing) (now : Nat) (use : Scope)
    (raised : p.scope.barrier < use.barrier) : permits p now use = false := by
  have : use ≠ p.scope := fun eq => by simp [eq] at raised
  simp [permits, this]

theorem expired (p : Standing) (now : Nat) (use : Scope) (late : p.expires ≤ now) :
    permits p now use = false := by
  simp [permits, Nat.not_lt.mpr late]

-- A record written before the attempt shows intent. Only a provider's
-- confirmation shows the result.
inductive Outcome where
  | recorded
  | confirmed
  | failed
  | unknown
deriving DecidableEq

inductive Reply where
  | success
  | failure
  | lost

def settle : Outcome → Reply → Outcome
  | .recorded, .success | .unknown, .success => .confirmed
  | .recorded, .failure | .unknown, .failure => .failed
  | .recorded, .lost => .unknown
  | o, _ => o

theorem lostIsUnknown : settle .recorded .lost = .unknown := rfl

theorem confirmedNeedsReply {o : Outcome} {r : Reply} (before : o ≠ .confirmed)
    (after : settle o r = .confirmed) : r = .success := by
  cases o <;> cases r <;> simp_all [settle]

-- Examples. Digests are the blobs themselves.
example : fetch id [fun _ => none, fun _ => some 9, fun d => some d] 4 = some 4 := by decide
example : fetch id [fun _ => none, fun _ => some 9] 4 = none := by decide
-- The new head points to a book which still references an older item.
private def tree : Manifest := ⟨8,[8,7,6],fun x => if x = 8 then [7] else if x = 7 then [6] else []⟩
private def migrating : Storage Nat :=
  ⟨[1,2],fun id d => if id = 2 ∧ d = 6 then none else some d,id⟩
private def complete : Storage Nat := ⟨[1,2],fun _ d => some d,id⟩
private def publish (m : Manifest) (store : Storage Nat) := save ⟨3,7⟩ ⟨3,7⟩ m 2 store
example : publish tree migrating = ⟨3,7⟩ := by decide +kernel
example : publish {tree with inventory := [8,7]} complete = ⟨3,7⟩ := by decide +kernel
example : publish tree {complete with roster := [1,1]} = ⟨3,7⟩ := by decide +kernel
example : publish tree {complete with read := fun i d => some (if i = 2 then 99 else d)}
    = ⟨3,7⟩ := by decide +kernel
example : publish tree complete = ⟨4,8⟩ := by decide +kernel
example : fetch id (remaining complete [1]) 6 = some 6 := by decide

-- Box 9 replaces the root and links to the unchanged book 7. A silently lost
-- copy of item 6 breaks the result, although every new box has two copies.
private def linked : Manifest :=
  ⟨8,[8,7,6],fun x => if x = 8 ∨ x = 9 then [7] else if x = 7 then [6] else []⟩
example : Durable (extend linked 9 [9]) complete 2 := by decide +kernel
example : 2 ≤ (copies migrating 9).length ∧ ¬ Durable (extend linked 9 [9]) migrating 2 := by
  decide +kernel

end Vaults.CloudVault
