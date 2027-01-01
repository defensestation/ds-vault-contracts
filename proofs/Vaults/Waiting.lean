/-!
Openings that wait on a device until a save carries them into the vault's log.

A save can count although the device locks, stops or loses the connection
before it hears so. Each try is therefore noted before it is sent, by the
digest of its log page and the number of openings in it. The page numbers here
stand for those digests. Only this device writes its own log.
-/
namespace Vaults.Waiting

structure State where
  seen : Nat               -- the newest own page this device knows of
  head : Nat               -- the newest own page in the vault
  waiting : List Nat
  tries : List (Nat × Nat) -- page, and how many waiting openings are in it
  logged : List Nat
  all : List Nat           -- every opening that happened, in order

inductive Step : State → State → Prop
  | opening (s : State) (x : Nat) :
      Step s {s with waiting := s.waiting ++ [x], all := s.all ++ [x]}
  -- Noted on the device before anything is sent. It may never arrive.
  | attempt (s : State) (page n : Nat) (fits : n ≤ s.waiting.length)
      (fresh : page ≠ s.seen ∧ page ≠ s.head ∧ page ∉ s.tries.map Prod.fst) :
      Step s {s with tries := (page, n) :: s.tries}
  -- A try counts only on top of the version it was made for. The device may
  -- not hear about it.
  | lands (s : State) (page n : Nat) (sent : (page, n) ∈ s.tries) (current : s.head = s.seen) :
      Step s {s with head := page, logged := s.logged ++ s.waiting.take n}
  -- The device reads the vault, finds one of its tries and settles it.
  | look (s : State) (n : Nat) (found : (s.head, n) ∈ s.tries) (news : s.head ≠ s.seen) :
      Step s {s with seen := s.head, waiting := s.waiting.drop n, tries := []}

def Good (s : State) : Prop :=
  (s.tries.map Prod.fst).Nodup ∧ (∀ t ∈ s.tries, t.2 ≤ s.waiting.length ∧ t.1 ≠ s.seen) ∧
  ((s.head = s.seen ∧ s.logged ++ s.waiting = s.all) ∨
    (s.head ≠ s.seen ∧ ∃ n, (s.head, n) ∈ s.tries ∧ s.logged ++ s.waiting.drop n = s.all))

theorem onePerPage {ts : List (Nat × Nat)} (unique : (ts.map Prod.fst).Nodup) {p a b : Nat}
    (x : (p, a) ∈ ts) (y : (p, b) ∈ ts) : a = b := by
  induction ts with
  | nil => simp at x
  | cons t rest ih =>
    simp only [List.map_cons, List.nodup_cons] at unique
    rcases List.mem_cons.mp x with hx | hx <;> rcases List.mem_cons.mp y with hy | hy
    · exact congrArg Prod.snd (hx.trans hy.symm)
    · exact absurd (List.mem_map.mpr ⟨_, hy, by rw [← hx]⟩) unique.1
    · exact absurd (List.mem_map.mpr ⟨_, hx, by rw [← hy]⟩) unique.1
    · exact ih unique.2 hx hy

theorem staysGood {s t : State} (good : Good s) (step : Step s t) : Good t := by
  obtain ⟨unique, bounds, truth⟩ := good
  cases step with
  | opening x =>
    refine ⟨unique, fun t m => ⟨?_, (bounds t m).2⟩, ?_⟩
    · have := (bounds t m).1; simp; omega
    · rcases truth with ⟨h, e⟩ | ⟨h, n, m, e⟩
      · exact .inl ⟨h, by simp [← e]⟩
      · refine .inr ⟨h, n, m, ?_⟩
        simp only
        rw [List.drop_append_of_le_length (bounds _ m).1, ← List.append_assoc, e]
  | attempt page n fits fresh =>
    refine ⟨by simpa using ⟨by simpa using fresh.2.2, unique⟩, ?_, ?_⟩
    · intro t m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨fits, fresh.1⟩
      · exact bounds t m
    · rcases truth with h | ⟨h, k, m, e⟩
      · exact .inl h
      · exact .inr ⟨h, k, List.mem_cons_of_mem _ m, e⟩
  | lands page n sent current =>
    refine ⟨unique, bounds, .inr ⟨(bounds _ sent).2, n, sent, ?_⟩⟩
    rcases truth with ⟨_, e⟩ | ⟨h, _⟩
    · simpa using e
    · exact absurd current h
  | look n found news =>
    refine ⟨by simp, by simp, .inl ⟨rfl, ?_⟩⟩
    rcases truth with ⟨h, _⟩ | ⟨_, k, m, e⟩
    · exact absurd h news
    · exact onePerPage unique m found ▸ e

inductive Reach : State → State → Prop
  | here (s : State) : Reach s s
  | next {s t u : State} (path : Reach s t) (step : Step t u) : Reach s u

def new : State := ⟨0, 0, [], [], [], []⟩

theorem reachGood {s : State} (path : Reach new s) : Good s := by
  generalize eq : new = start at path
  induction path with
  | here => subst eq; exact ⟨by simp [new], by simp [new], .inl ⟨rfl, rfl⟩⟩
  | next _ step ih => exact staysGood ih step

/-- Whatever was cut off, once the device has looked, every opening is either in
the vault's log or still waiting. None is lost and none is there twice. -/
theorem exactlyOnce {s : State} (path : Reach new s) (looked : s.head = s.seen) :
    s.logged ++ s.waiting = s.all := by
  have good := reachGood path
  rcases good.2.2 with ⟨_, e⟩ | ⟨h, _⟩
  · exact e
  · exact absurd looked h

/-- Why the rule is needed: a device that forgets its try and sends the same
openings again puts them in the log twice. -/
theorem forgettingDoubles (logged waiting : List Nat) (some : waiting ≠ []) :
    (logged ++ waiting) ++ waiting ≠ logged ++ waiting := by
  simpa using some

end Vaults.Waiting
