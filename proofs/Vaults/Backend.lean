import Vaults.Continuity

namespace Vaults.Backend
open Continuity

-- A register may be a hosted service, a Git branch, a ledger account or a
-- witness group. It stores one value and replaces it only from the slot the
-- writer read. It cannot read the vault and checks no approval.
structure Register where
  slot : Nat
  tip : Nat
deriving DecidableEq

def swap (r : Register) (expected tip : Nat) : Register :=
  if expected = r.slot then ⟨r.slot + 1, tip⟩ else r

theorem oneSwap {r : Register} {e x y : Nat} (won : swap r e x ≠ r) :
    swap (swap r e x) e y = swap r e x := by
  by_cases h : e = r.slot <;> simp_all [swap]

-- Clients keep the signed history themselves. The approver set is the digest
-- of the public keys that may approve plans.
structure Record where
  anchor : Anchor
  approvers : Nat
deriving DecidableEq

deriving instance DecidableEq for Evidence, Write

inductive Change where
  | save (w : Write)
  | plan (e : Evidence) (approvers : Nat)
  | clean (signer : Nat)
  | freeze (signer : Nat)
deriving DecidableEq

def Live (a : Anchor) (signer : Nat) : Prop :=
  signer ∈ a.writers ∧ signer ∉ a.blocked ∧ a.frozen = false
instance : Decidable (Live a s) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def approversAfter (a : Record) (p : Plan) (next : Nat) : Nat :=
  match p.action with
  | .recover .. | .replaceApprover .. => next
  | _ => a.approvers

-- What a later reader can recheck from one entry and the record before it.
-- Expiry is absent: nothing in a plain register proves when a swap happened.
def follows (a b : Record) : Change → Prop
  | .save w => w.expected = a.anchor ∧ w.valid = true ∧ Live a.anchor w.signer ∧
      b = {a with anchor.head := ⟨a.anchor.head.sequence + 1, w.signedDigest⟩}
  | .plan e k => e.plan.expected = a.anchor ∧ e.plan.destination ≠ 0 ∧
      (e.plan.destination = a.anchor.pointer ∨ e.terminal = true ∨ e.emergency = true) ∧
      right a.anchor e = true ∧ b = ⟨advance a.anchor e.plan, approversAfter a e.plan k⟩
  | .clean s => Live a.anchor s ∧
      b = {a with anchor.inventoryVersion := a.anchor.inventoryVersion + 1}
  | .freeze s => Live a.anchor s ∧ b = {a with anchor.frozen := true}

instance (a b : Record) (c : Change) : Decidable (follows a b c) := by
  cases c <;> unfold follows <;> infer_instance

-- Newest entry first. Each entry commits to the one before it by digest, so
-- an ideal digest identifies the entire older history.
abbrev Log := List (Change × Record)

def last (start : Record) : Log → Record
  | [] => start
  | (_, r) :: _ => r

def Valid (start : Record) : Log → Prop
  | [] => True
  | (c, r) :: rest => follows (last start rest) r c ∧ Valid start rest

instance decValid (start : Record) : (log : Log) → Decidable (Valid start log)
  | [] => isTrue trivial
  | (_, _) :: rest => @instDecidableAnd _ _ inferInstance (decValid start rest)

-- A device that has only a recovery kit can't open entries from before its
-- root was made, so it starts at a later entry. From a genuine one it accepts
-- exactly the same entries and reaches the same record as a device that
-- checked everything. Whether the start is genuine is not shown here.
theorem startLater (start : Record) (new old : Log) :
    Valid start (new ++ old) ↔ Valid (last start old) new ∧ Valid start old := by
  induction new with
  | nil => simp [Valid]
  | cons e rest ih =>
    obtain ⟨c, r⟩ := e
    have same : last start (rest ++ old) = last (last start old) rest := by cases rest <;> rfl
    simp only [List.cons_append, Valid, ih, same, and_assoc]

theorem sameRecord (start : Record) (new old : Log) :
    last start (new ++ old) = last (last start old) new := by cases new <;> rfl

-- A device moves only to a fully checked extension of what it last accepted.
def accept (start : Record) (seen offered : Log) : Log :=
  if Valid start offered ∧ seen <:+ offered then offered else seen

variable {start a b c : Record} {seen offered : Log}

theorem noRollback : seen <:+ accept start seen offered := by
  unfold accept
  split
  · rename_i h; exact h.2
  · exact List.suffix_refl _

-- Whoever controls the register can block progress. They cannot make a device
-- accept a change that the rules refuse.
theorem junkIgnored (bad : ¬ Valid start offered) : accept start seen offered = seen := by
  simp [accept, bad]

theorem staysValid (ok : Valid start seen) : Valid start (accept start seen offered) := by
  unfold accept
  split
  · rename_i h; exact h.1
  · exact ok

-- Once two devices hold different branches, nothing they accept later can
-- merge them. Comparing histories therefore always exposes the split.
theorem forkStays {x y x' y' : Log} (xy : ¬ x <:+ y) (yx : ¬ y <:+ x)
    (hx : x <:+ x') (hy : y <:+ y') : ¬ x' <:+ y' ∧ ¬ y' <:+ x' := by
  constructor <;> intro h
  · rcases List.suffix_or_suffix_of_suffix (hx.trans h) hy with k | k
    · exact xy k
    · exact yx k
  · rcases List.suffix_or_suffix_of_suffix hx (hy.trans h) with k | k
    · exact xy k
    · exact yx k

theorem noFalseAlarm {x y whole : Log} (hx : x <:+ whole) (hy : y <:+ whole) :
    x <:+ y ∨ y <:+ x := List.suffix_or_suffix_of_suffix hx hy

-- A new device has no history. It compares independent mirrors instead.
def fresh (start : Record) (primary : Log) (mirrors : List Log) : Option Log :=
  if Valid start primary ∧ ∀ m ∈ mirrors, m <:+ primary then some primary else none

theorem oneHonestMirror {primary got latest : Log} {mirrors : List Log}
    (honest : latest ∈ mirrors) (ok : fresh start primary mirrors = some got) :
    latest <:+ got := by
  unfold fresh at ok
  split at ok
  · rename_i h
    cases ok
    exact h.2 latest honest
  · contradiction

-- The log accepts exactly the owner-record transitions already proved.
theorem publishFollows {B : Type} {s : State} {current : Option Anchor} {c : Candidate B}
    {cut : Boundary} (k next : Nat)
    (won : (publish s current c cut).anchor.epoch ≠ s.anchor.epoch) :
    follows ⟨s.anchor, k⟩ ⟨(publish s current c cut).anchor,
      approversAfter ⟨s.anchor, k⟩ c.evidence.plan next⟩ (.plan c.evidence next) := by
  obtain ⟨valid, _, eq⟩ := advanced won
  obtain ⟨_, bound, _, _, some, fence, ok⟩ := valid.1
  exact ⟨bound, some, fence, ok, by rw [eq]⟩

theorem writeFollows {B : Type} {s t : State} {current : Option Anchor} {w : Write}
    {d : Maintenance.Delta} {now : Nat} {store : CloudVault.Storage B} (k : Nat)
    (won : write s current w d now store = some t) :
    follows ⟨s.anchor, k⟩ ⟨t.anchor, k⟩ (.save w) := by
  unfold write at won
  split at won
  · rename_i h
    obtain ⟨_, bound, valid, member, free, thaw, same, _⟩ := h.1
    simp only [Option.map_eq_some_iff] at won
    obtain ⟨n, _, rfl⟩ := won
    exact ⟨bound, valid, ⟨member, free, thaw⟩, by rw [same]⟩
  · contradiction

theorem removedCannotSave {w : Write} (gone : w.signer ∈ a.anchor.blocked) :
    ¬ follows a b (.save w) := fun h => h.2.2.1.2.1 gone

theorem approversFixed {e : Evidence} {k : Nat} (h : follows a b (.plan e k))
    (other : ∀ d r c, e.plan.action ≠ .recover d r c)
    (same : ∀ d o, e.plan.action ≠ .replaceApprover d o) : b.approvers = a.approvers := by
  obtain ⟨_, _, _, _, rfl⟩ := h
  unfold approversAfter
  split
  · rename_i eq; exact absurd eq (other _ _ _)
  · rename_i eq; exact absurd eq (same _ _)
  · rfl

-- Records only move forward, so an approval bound to an earlier record is
-- dead for good, even in a register that keeps no clock.
def weight (a : Anchor) : Nat :=
  a.head.sequence + a.inventoryVersion + if a.frozen then 1 else 0
def Later (a b : Anchor) : Prop :=
  a.epoch < b.epoch ∨ (a.epoch = b.epoch ∧ weight a < weight b)

theorem forward {ch : Change} (h : follows a b ch) : Later a.anchor b.anchor := by
  cases ch with
  | save w => obtain ⟨_, _, _, rfl⟩ := h; right; simp [weight]
  | plan e k =>
    obtain ⟨_, _, _, _, rfl⟩ := h
    left
    cases eq : e.plan.action <;> simp [advance, eq]
  | clean s => obtain ⟨_, rfl⟩ := h; right; simp [weight]
  | freeze s => obtain ⟨⟨_, _, thaw⟩, rfl⟩ := h; right; simp [weight, thaw]

theorem laterTrans {a b c : Anchor} (x : Later a b) (y : Later b c) : Later a c := by
  unfold Later at *; omega

theorem newest {log : Log} (ok : Valid start log) {entry : Change × Record}
    (old : entry ∈ log) : entry.2 = last start log ∨ Later entry.2.anchor (last start log).anchor := by
  induction log with
  | nil => simp at old
  | cons head rest ih =>
    obtain ⟨ch, r⟩ := head
    rcases List.mem_cons.1 old with rfl | old
    · exact .inl rfl
    · right
      rcases ih ok.2 old with eq | less
      · rw [eq]; exact forward ok.1
      · exact laterTrans less (forward ok.1)

theorem approvalDies {log : Log} {e : Evidence} {k : Nat} {entry : Change × Record}
    (ok : Valid start log) (next : follows (last start log) b (.plan e k))
    (old : entry ∈ log) (superseded : entry.2 ≠ last start log) :
    e.plan.expected ≠ entry.2.anchor := by
  intro same
  have less := (newest ok old).resolve_left superseded
  rw [← same, next.1] at less
  unfold Later at less; omega

-- A witness group certifies a tip when enough members sign it for one slot.
-- With fewer than 2q - n dishonest members, two tips can't both be certified.
theorem overlap (w : List Nat) (p q : Nat → Bool) :
    w.countP p + w.countP q ≤ w.length + w.countP (fun i => p i && q i) := by
  induction w with
  | nil => simp
  | cons i rest ih =>
    simp only [List.countP_cons, List.length_cons]
    cases p i <;> cases q i <;> simp <;> omega

theorem oneCertificate {w : List Nat} {signed : Nat → Nat → Bool} {honest : Nat → Bool}
    {q f x y : Nat} (faulty : w.countP (fun i => !honest i) ≤ f)
    (once : ∀ i, honest i = true → signed i x = true → signed i y = true → x = y)
    (room : w.length + f < 2 * q)
    (hx : q ≤ w.countP (signed · x)) (hy : q ≤ w.countP (signed · y)) : x = y := by
  apply Classical.byContradiction
  intro ne
  have both := overlap w (signed · x) (signed · y)
  have few : w.countP (fun i => signed i x && signed i y) ≤ w.countP (fun i => !honest i) := by
    apply List.countP_mono_left
    intro i _ h
    simp only [Bool.and_eq_true] at h
    cases eq : honest i
    · rfl
    · exact absurd (once i eq h.1 h.2) ne
  omega

end Vaults.Backend
