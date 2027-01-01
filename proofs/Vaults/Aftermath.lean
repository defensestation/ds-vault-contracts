/-!
What must still hold after a device or a person is shut out.

Four rules: a freeze always has a way out, a
locker the thief had open gets new keys before anything new goes in, a log can be
sealed again without breaking its links, and approval keys stay well formed.
Keys and digests are ideal. Reaching storage is never assumed to be hard.
-/
namespace Vaults.Aftermath

/-! ### Freezing -/

/-- Which key, if any, holds each role. 7 resolves a conflict and 9 fences. -/
abbrev Approvers := Nat → Option Nat

def mayFreeze (a : Approvers) : Bool := (a 7).isSome && (a 9).isSome
def mayUnfreeze (a : Approvers) (signed : List Nat) : Prop :=
  ∃ r f, a 7 = some r ∧ a 9 = some f ∧ r ∈ signed ∧ f ∈ signed

/-- A vault that can be frozen can be unfrozen by keys the owner chose. -/
theorem freezeHasExit {a : Approvers} (ok : mayFreeze a = true) : ∃ signed, mayUnfreeze a signed := by
  simp only [mayFreeze, Bool.and_eq_true, Option.isSome_iff_exists] at ok
  obtain ⟨⟨r, hr⟩, f, hf⟩ := ok
  exact ⟨[r, f], r, f, hr, hf, by simp, by simp⟩

/-- Why the rule is needed: without one of the roles, no signatures ever help. -/
theorem noRoleNoExit {a : Approvers} (missing : mayFreeze a = false) (signed : List Nat) :
    ¬ mayUnfreeze a signed := by
  rintro ⟨r, f, hr, hf, -, -⟩
  simp [mayFreeze, hr, hf] at missing

/-! ### Lockers with an extra lock -/

/-- `known` holds the locker keys that someone shut out may have. `later` holds
the key used for each save made since then. -/
structure Locker where
  key : Nat
  marked : Bool
  known : List Nat
  later : List Nat

inductive Step : Locker → Locker → Prop
  | shutOut (l : Locker) : Step l ⟨l.key, true, l.key :: l.known, l.later⟩
  | save (l : Locker) (clear : l.marked = false) : Step l {l with later := l.key :: l.later}
  | renew (l : Locker) (key : Nat) (fresh : key ∉ l.known) :
      Step l ⟨key, false, l.known, key :: l.later⟩

/-- An unmarked locker never uses a key that someone shut out has. -/
def Safe (l : Locker) : Prop := l.marked = false → l.key ∉ l.known

theorem staysSafe {l m : Locker} (safe : Safe l) (step : Step l m) : Safe m := by
  cases step with
  | shutOut => intro h; cases h
  | save clear => exact safe
  | renew key fresh => intro _; exact fresh

/-- Each save uses a key that nobody shut out had at that time. -/
theorem savedUnderFreshKey {l m : Locker} (safe : Safe l) (step : Step l m)
    {k : Nat} (saved : m.later = k :: l.later) : k ∉ m.known := by
  cases step with
  | shutOut => exact absurd (congrArg List.length saved) (by simp)
  | save clear => simp only [List.cons.injEq] at saved; exact saved.1 ▸ safe clear
  | renew key fresh => simp only [List.cons.injEq] at saved; exact saved.1 ▸ fresh

/-! ### The activity log -/

/-- A page has signed contents that name the page before by its signed contents.
The box address isn't signed, because it changes when the page is sealed again. -/
structure Page (S D : Type) where
  signed : S
  before : Option D
  address : Nat

/-- Newest page first. -/
def linked {S D : Type} (digest : S × Option D → D) : List (Page S D) → Prop
  | [] => True
  | [p] => p.before = none
  | p :: q :: rest => p.before = some (digest (q.signed, q.before)) ∧ linked digest (q :: rest)

theorem resealKeepsLinks {S D : Type} (digest : S × Option D → D) (move : Page S D → Nat) :
    ∀ log, linked digest log → linked digest (log.map fun p => {p with address := move p})
  | [], _ => trivial
  | [_], h => h
  | _ :: q :: rest, h => ⟨h.1, resealKeepsLinks digest move (q :: rest) h.2⟩

/-- The newest page fixes every older one, whoever sealed the log again. -/
theorem newestFixesLog {S D : Type} {digest : S × Option D → D}
    (inj : ∀ x y, digest x = digest y → x = y) :
    ∀ (a b : List (Page S D)) (p q : Page S D), a.length = b.length →
      linked digest (p :: a) → linked digest (q :: b) → p.signed = q.signed → p.before = q.before →
      (p :: a).map (fun x => (x.signed, x.before)) = (q :: b).map (fun x => (x.signed, x.before))
  | [], [], p, q, _, _, _, hs, hb => by simp [hs, hb]
  | [], _ :: _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp at h
  | x :: a, y :: b, p, q, h, la, lb, hs, hb => by
      have e := inj _ _ (Option.some.inj (la.1.symm.trans (hb.trans lb.1)))
      have rest := newestFixesLog inj a b x y (by simpa using h) la.2 lb.2
        (congrArg Prod.fst e) (congrArg Prod.snd e)
      rw [List.map_cons, rest, List.map_cons, hs, hb]
      rfl

/-! ### Approval keys -/

/-- There is an owner key, and no trusted person holds an approval key. -/
def Good (a : Approvers) (people : List Nat) : Prop :=
  (a 1).isSome ∧ ∀ role key, a role = some key → key ∉ people

def replace (a : Approvers) (lost fresh : Nat) : Approvers :=
  fun role => if a role = some lost then some fresh else a role

theorem replacementStaysGood {a : Approvers} {people : List Nat} {lost fresh : Nat}
    (good : Good a people) (outside : fresh ∉ people) : Good (replace a lost fresh) people := by
  refine ⟨?_, fun role key h => ?_⟩
  · unfold replace; split
    · rfl
    · exact good.1
  · unfold replace at h; split at h
    · exact Option.some.inj h ▸ outside
    · exact good.2 role key h

end Vaults.Aftermath
