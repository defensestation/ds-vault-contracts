/-!
Temporary logins ("services" in the format). The name of each login says when it
ends, so a host needs no memory of its own to remove it.
-/
namespace Vaults.Leases

-- A user at the provider. `person` is anyone whose name isn't one of ours.
inductive User where
  | person (name : Nat)
  | temporary (tag ends random : Nat)
deriving DecidableEq

structure State where
  now : Nat
  users : List User
  memory : List User      -- what a host remembers. Only the last theorem uses it.

def due (now : Nat) (closed : Nat → Bool) : User → Bool
  | .person _ => false
  | .temporary tag ends _ => decide (ends ≤ now) || closed tag

def sweep (now : Nat) (closed : Nat → Bool) (users : List User) : List User :=
  users.filter fun u => !due now closed u

def live (now tag : Nat) (users : List User) : Nat :=
  users.countP fun u => match u with
    | .temporary t ends _ => t == tag && decide (now < ends)
    | .person _ => false

-- The host may stop or be replaced between any two steps. An answer that got
-- lost is `make`, because the login may be there.
inductive Step (longest : Nat) (most : Nat → Nat) : State → State → Prop
  | make (s : State) (tag life random : Nat) (short : life ≤ longest) (room : live s.now tag s.users < most tag) :
      Step longest most s {s with users := .temporary tag (s.now + life) random :: s.users, memory := .temporary tag (s.now + life) random :: s.memory}
  | sweep (s : State) (closed : Nat → Bool) : Step longest most s {s with users := sweep s.now closed s.users}
  | tick (s : State) (n : Nat) : Step longest most s {s with now := s.now + n}
  | lost (s : State) : Step longest most s {s with memory := []}

inductive Reach (longest : Nat) (most : Nat → Nat) : State → State → Prop
  | here (s : State) : Reach longest most s s
  | next {s t u : State} (path : Reach longest most s t) (step : Step longest most t u) : Reach longest most s u

/-- After a sweep, no login is left whose time has passed. -/
theorem noneOverdue {now : Nat} {closed : Nat → Bool} {users : List User} {tag ends random : Nat}
    (h : .temporary tag ends random ∈ sweep now closed users) : now < ends ∧ closed tag = false := by
  have := (List.mem_filter.mp h).2
  simpa [due] using this

/-- A sweep never touches a user that the host didn't make. -/
theorem peopleStay (now : Nat) (closed : Nat → Bool) (users : List User) (name : Nat) :
    .person name ∈ sweep now closed users ↔ .person name ∈ users := by
  simp [sweep, due]

/-- A login that still runs under an open rule stays. -/
theorem runningStays {now : Nat} {closed : Nat → Bool} {users : List User} {tag ends random : Nat}
    (h : .temporary tag ends random ∈ users) (early : now < ends) (isOpen : closed tag = false) :
    .temporary tag ends random ∈ sweep now closed users := by
  simp [sweep, due, h, isOpen, Nat.not_le.mpr early]

def Bounded (longest : Nat) (s : State) : Prop :=
  ∀ tag ends random, .temporary tag ends random ∈ s.users → ends ≤ s.now + longest

theorem step {longest : Nat} {most : Nat → Nat} {s t : State} (ok : Bounded longest s) (h : Step longest most s t) : Bounded longest t := by
  intro tag ends random m
  cases h with
  | make tag' life random' short room =>
    simp only [List.mem_cons, User.temporary.injEq] at m
    rcases m with ⟨_, rfl, _⟩ | m
    · exact Nat.add_le_add_left short _
    · exact ok _ _ _ m
  | sweep closed => exact ok _ _ _ (List.mem_filter.mp m).1
  | tick n =>
    have := ok _ _ _ m
    simp only
    omega
  | lost => exact ok _ _ _ m

/-- Whatever happened before, also crashes and lost answers, any host that
sweeps once the longest time has passed removes every login made until then. -/
theorem allEnd {longest : Nat} {most : Nat → Nat} {s t : State} (none : Bounded longest s) (path : Reach longest most s t)
    (closed : Nat → Bool) {later : Nat} (passed : t.now + longest ≤ later) (tag ends random : Nat) :
    .temporary tag ends random ∉ sweep later closed t.users := by
  have ok : Bounded longest t := by
    induction path with
    | here => exact none
    | next _ h ih => exact step (ih (by
        cases h with
        | tick n => simp only at passed; omega
        | _ => exact passed)) h
  intro m
  have a := ok _ _ _ (List.mem_filter.mp m).1
  have b := (noneOverdue m).1
  omega

/-- One host never lets more logins run under a rule than it allows. -/
theorem withinMost {longest : Nat} {most : Nat → Nat} {s t : State} (tag : Nat)
    (ok : live s.now tag s.users ≤ most tag) (h : Step longest most s t) : live t.now tag t.users ≤ most tag := by
  cases h with
  | make tag' life random short room =>
    simp only [live, List.countP_cons]
    by_cases e : tag' = tag
    · subst e
      have := room
      simp only [live] at this
      split <;> omega
    · have : (tag' == tag) = false := by simp [e]
      simp only [this, Bool.false_and, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact ok
  | sweep closed =>
    refine Nat.le_trans ?_ ok
    exact List.Sublist.countP_le List.filter_sublist
  | tick n =>
    refine Nat.le_trans ?_ ok
    apply List.countP_mono_left
    intro u _ h
    cases u with
    | person _ => exact h
    | temporary t ends r =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
      exact ⟨h.1, by omega⟩
  | lost => exact ok

/-- Closing a rule ends all its logins at the next sweep. -/
theorem closedEnds {now : Nat} {closed : Nat → Bool} {users : List User} {tag ends random : Nat} (shut : closed tag = true) :
    .temporary tag ends random ∉ sweep now closed users := by
  intro m
  have := (noneOverdue m).2
  rw [shut] at this
  cases this

/-- Why the name carries the time: a host that removes only what it remembers
leaves a login behind for good once its memory is lost. -/
theorem memoryLosesIt : ∃ s t : State, Step 5 (fun _ => 1) s t ∧ ∃ u ∈ t.users, due (t.now + 100) (fun _ => false) u = true ∧
    u ∈ t.users.filter fun x => !(t.memory.contains x) :=
  ⟨⟨0, [.temporary 1 5 7], [.temporary 1 5 7]⟩, ⟨0, [.temporary 1 5 7], []⟩, .lost _, .temporary 1 5 7, by simp, by simp [due], by simp⟩

end Vaults.Leases
