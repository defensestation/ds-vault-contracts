/-!
Letters that carry an item from one person to another ("Sharing" in the
format), seen from the recipient's side. Signatures are ideal: `signer` is the
person whose key really signed. One entry is kept for each sender and item.
-/
namespace Vaults.Letters

inductive Kind | item | ended | keysChanged
deriving DecidableEq

inductive Person | active | changed | blocked
deriving DecidableEq

structure Letter where
  sender : Nat
  signer : Nat
  item : Nat          -- the sender's vault and item together
  number : Nat
  expires : Nat
  kind : Kind
  place : Nat         -- the item's kind and websites
deriving DecidableEq

structure Share where
  last : Nat          -- the newest number that was dealt with
  active : Bool
  version : Nat       -- the recipient's own version after the last letter
deriving DecidableEq

structure State where
  people : Nat → Option Person
  shares : Nat → Nat → Option Share

inductive Decision | refuse | ask | apply | close | recheck
deriving DecidableEq

def valid (s : State) (now : Nat) (l : Letter) : Prop :=
  s.people l.sender = some .active ∧ l.signer = l.sender ∧ now < l.expires ∧
  (l.kind ≠ .keysChanged → ∀ x, s.shares l.sender l.item = some x → x.last < l.number)

/-- `version` and `place` describe the recipient's own copy as it is now. -/
noncomputable def decide (s : State) (now version place : Nat) (l : Letter) : Decision :=
  open Classical in
  if ¬ valid s now l then .refuse else
  match l.kind with
  | .keysChanged => .recheck
  | .ended => .close
  | .item => match s.shares l.sender l.item with
    | none => .ask
    | some x => if x.active ∧ x.version = version ∧ l.place = place then .apply else .ask

/-- What is kept once a letter was applied, answered or closed. -/
def settle (s : State) (l : Letter) (active : Bool) (version : Nat) : State :=
  match l.kind with
  | .keysChanged => {s with people := fun p => if p = l.sender then some .changed else s.people p}
  | _ => {s with shares := fun p i => if p = l.sender ∧ i = l.item then some ⟨l.number, active, version⟩ else s.shares p i}

variable {s : State} {now version place : Nat} {l m : Letter}

theorem refusedUnless (bad : ¬ valid s now l) : decide s now version place l = .refuse := by
  simp [decide, bad]

theorem acted (h : decide s now version place l ≠ .refuse) : valid s now l :=
  Classical.byContradiction fun bad => h (refusedUnless bad)

/-- Nothing happens for a letter unless a checked person signed it. -/
theorem onlyCheckedPeople (h : decide s now version place l ≠ .refuse) :
    s.people l.sender = some .active ∧ l.signer = l.sender := ⟨(acted h).1, (acted h).2.1⟩

theorem expiredRefused (late : l.expires ≤ now) : decide s now version place l = .refuse :=
  refusedUnless fun v => by have := v.2.2.1; omega

/-- A letter that was dealt with has no effect when it comes again, and nor
does an older version that arrives late. -/
theorem lateRefused {active : Bool} {own : Nat} (kind : l.kind ≠ .keysChanged)
    (same : m.sender = l.sender ∧ m.item = l.item) (mk : m.kind ≠ .keysChanged) (old : m.number ≤ l.number) :
    decide (settle s l active own) now version place m = .refuse := by
  refine refusedUnless fun v => ?_
  have h := v.2.2.2 mk ⟨l.number, active, own⟩ (by
    cases k : l.kind <;> simp_all [settle])
  simp only at h
  omega

theorem repeatRefused {active : Bool} {own : Nat} (kind : l.kind ≠ .keysChanged) :
    decide (settle s l active own) now version place l = .refuse :=
  lateRefused kind ⟨rfl, rfl⟩ kind (Nat.le_refl _)

/-- A saved item changes without a question only if the person accepted it
before, didn't change it since, and it still belongs to the same website. -/
theorem quietUpdate (h : decide s now version place l = .apply) :
    ∃ x, s.shares l.sender l.item = some x ∧ x.active = true ∧ x.version = version ∧ l.place = place := by
  have v := acted (s := s) (now := now) (version := version) (place := place) (l := l) (by rw [h]; decide)
  unfold decide at h
  simp only [v, not_true_eq_false, if_false] at h
  cases k : l.kind <;> simp only [k] at h
  · cases e : s.shares l.sender l.item with
    | none => simp [e] at h
    | some x =>
      simp only [e] at h
      split at h
      · next c => exact ⟨x, rfl, c.1, c.2.1, c.2.2⟩
      · simp at h
  all_goals simp at h

/-- After a share ended or was declined, nothing is updated quietly. -/
theorem endedNeverQuiet {own : Nat} (kind : l.kind ≠ .keysChanged) (same : m.sender = l.sender ∧ m.item = l.item) :
    decide (settle s l false own) now version place m ≠ .apply := by
  intro h
  obtain ⟨x, e, a, _⟩ := quietUpdate h
  cases k : l.kind <;> simp_all [settle]
  all_goals (rw [← e] at a; simp at a)

/-- Once a person says that their keys changed, the old keys do nothing. -/
theorem changedKeysStop {active : Bool} {own : Nat} (kind : l.kind = .keysChanged) (same : m.sender = l.sender) :
    decide (settle s l active own) now version place m = .refuse :=
  refusedUnless fun v => by have := v.1; simp [settle, kind, same] at this

/-- One person's letters never touch what another person sent. -/
theorem othersUntouched {active : Bool} {own p i : Nat} (other : p ≠ l.sender) :
    (settle s l active own).shares p i = s.shares p i ∧ (settle s l active own).people p = s.people p := by
  cases k : l.kind <;> simp [settle, k, other]

/-- The limit: until that message arrives, a thief with the old identity can
still update an item. The format therefore asks for a new identity at once. -/
theorem stolenIdentityWorks : ∃ (s : State) (l : Letter), decide s 0 1 5 l = .apply := by
  refine ⟨⟨fun _ => some .active, fun _ _ => some ⟨1, true, 1⟩⟩, ⟨0, 0, 0, 2, 9, .item, 5⟩, ?_⟩
  simp [decide, valid]

/-! The sender's side. Several devices share one vault. A device makes a letter
with the next number and sends it only after its save counted. -/
structure Sender where
  next : Nat
  sent : List (Nat × Nat)   -- number, and the version of the item in it
  version : Nat

inductive Send : Sender → Sender → Prop
  | edit (s : Sender) : Send s {s with version := s.version + 1}
  -- The save counts only on the newest state, so the number is still free.
  | send (s : Sender) : Send s {s with next := s.next + 1, sent := (s.next, s.version) :: s.sent}
  -- The same parcel may be sent again when the answer was lost.
  | again (s : Sender) (l : Nat × Nat) (was : l ∈ s.sent) : Send s {s with sent := l :: s.sent}

inductive Sends : Sender → Sender → Prop
  | here (s : Sender) : Sends s s
  | next {s t u : Sender} (path : Sends s t) (step : Send t u) : Sends s u

def InOrder (s : Sender) : Prop :=
  (∀ l ∈ s.sent, l.1 < s.next ∧ l.2 ≤ s.version) ∧ ∀ l ∈ s.sent, ∀ m ∈ s.sent, l.1 ≤ m.1 → l.2 ≤ m.2 ∧ (l.1 = m.1 → l = m)

theorem inOrder {s : Sender} (path : Sends ⟨0, [], 0⟩ s) : InOrder s := by
  generalize eq : (⟨0, [], 0⟩ : Sender) = a at path
  induction path with
  | here => subst eq; exact ⟨by simp, by simp⟩
  | next _ h ih =>
    obtain ⟨low, order⟩ := ih
    cases h with
    | edit => exact ⟨fun l m => ⟨(low l m).1, Nat.le_succ_of_le (low l m).2⟩, order⟩
    | send =>
      constructor
      · intro l m
        rcases List.mem_cons.mp m with rfl | m
        · exact ⟨Nat.lt_succ_self _, Nat.le_refl _⟩
        · exact ⟨Nat.lt_succ_of_lt (low l m).1, (low l m).2⟩
      · intro l hl m hm le
        rcases List.mem_cons.mp hl with rfl | hl <;> rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨Nat.le_refl _, fun _ => rfl⟩
        · have := (low m hm).1; simp only at le; omega
        · exact ⟨(low l hl).2, fun e => by have := (low l hl).1; simp only at e; omega⟩
        · exact order l hl m hm le
    | again l0 was =>
      have back : ∀ l ∈ l0 :: _, l ∈ _ := fun l m => (List.mem_cons.mp m).elim (fun e => e ▸ was) id
      exact ⟨fun l m => low l (back l m), fun l hl m hm le => order l (back l hl) m (back m hm) le⟩

/-- A recipient who keeps the highest number has the newest version of all
letters that arrived, whatever their order and however often each came. -/
theorem highestIsNewest {s : Sender} (path : Sends ⟨0, [], 0⟩ s) {l m : Nat × Nat} (hl : l ∈ s.sent)
    (hm : m ∈ s.sent) (higher : l.1 ≤ m.1) : l.2 ≤ m.2 := ((inOrder path).2 l hl m hm higher).1

/-- One number never stands for two letters. -/
theorem numberOnce {s : Sender} (path : Sends ⟨0, [], 0⟩ s) {l m : Nat × Nat} (hl : l ∈ s.sent)
    (hm : m ∈ s.sent) (same : l.1 = m.1) : l = m := ((inOrder path).2 l hl m hm (Nat.le_of_eq same)).2 same

/-- Why the save comes first: two devices that send before saving can use one
number for different versions, and the recipient then drops the newer one. -/
theorem sendingFirstClashes : ∃ l m : Nat × Nat, l.1 = m.1 ∧ l.2 < m.2 := ⟨(0, 1), (0, 2), rfl, by decide⟩

end Vaults.Letters
