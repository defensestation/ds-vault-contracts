namespace Vaults.Trustees

-- Two of three with plain XOR. Two parts are random and the third makes all
-- three join to the root. Each person holds the two parts that don't carry
-- their own number.
variable {w : Nat}

inductive Person where
  | one | two | three
deriving DecidableEq

structure Parts (w : Nat) where
  first : BitVec w
  second : BitVec w
  third : BitVec w
deriving DecidableEq

def deal (root a b : BitVec w) : Parts w := ⟨a, b, root ^^^ a ^^^ b⟩
def join (p : Parts w) : BitVec w := p.first ^^^ p.second ^^^ p.third

def view (p : Parts w) : Person → BitVec w × BitVec w
  | .one => (p.second, p.third)
  | .two => (p.first, p.third)
  | .three => (p.first, p.second)

theorem joins (root a b : BitVec w) : join (deal root a b) = root := by
  ext i h
  simp only [join, deal, BitVec.getElem_xor]
  cases root[i] <;> cases a[i] <;> cases b[i] <;> rfl

-- Any two different people hold all three parts between them.
theorem anyTwo {p q : Parts w} {x y : Person} (ne : x ≠ y)
    (samex : view p x = view q x) (samey : view p y = view q y) : p = q := by
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨q1, q2, q3⟩ := q
  cases x <;> cases y <;> simp_all [view]

-- What one person sees fits every possible root, in exactly one way each. The
-- random parts are uniform, so the view says nothing about the root.
theorem oneSeesNothing (x : Person) (seen : BitVec w × BitVec w) (root : BitVec w) :
    ∃ a b, view (deal root a b) x = seen ∧
      ∀ c d, view (deal root c d) x = seen → c = a ∧ d = b := by
  obtain ⟨u, v⟩ := seen
  have undo (r s t : BitVec w) : r ^^^ (r ^^^ s ^^^ t) ^^^ s = t := by
    ext i h
    simp only [BitVec.getElem_xor]
    cases r[i] <;> cases s[i] <;> cases t[i] <;> rfl
  have undo' (r s t : BitVec w) : r ^^^ s ^^^ (r ^^^ s ^^^ t) = t := by
    ext i h
    simp only [BitVec.getElem_xor]
    cases r[i] <;> cases s[i] <;> cases t[i] <;> rfl
  have move (r c s : BitVec w) : r ^^^ (r ^^^ c ^^^ s) ^^^ s = c := by
    ext i h
    simp only [BitVec.getElem_xor]
    cases r[i] <;> cases c[i] <;> cases s[i] <;> rfl
  cases x with
  | one =>
    refine ⟨root ^^^ v ^^^ u, u, ?_, ?_⟩
    · simp only [view, deal, Prod.mk.injEq, true_and]
      have h := undo root v u
      have k := move root v u
      exact k
    · rintro c d h
      simp only [view, deal, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨(move root c d).symm, rfl⟩
  | two =>
    refine ⟨u, root ^^^ u ^^^ v, ?_, ?_⟩
    · simp only [view, deal, Prod.mk.injEq, true_and]
      exact undo' root u v
    · rintro c d h
      simp only [view, deal, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, (undo' root c d).symm⟩
  | three =>
    refine ⟨u, v, rfl, ?_⟩
    rintro c d h
    simp only [view, deal, Prod.mk.injEq] at h
    exact h

-- The dealing lists a digest of each part, so a false part is noticed and the
-- person who sent it is known.
def sound {D : Type} [DecidableEq D] (digest : BitVec w → D) (listed : Parts w) (p : Parts w) : Bool :=
  digest p.first = digest listed.first ∧ digest p.second = digest listed.second ∧
  digest p.third = digest listed.third

theorem falsePartNoticed {D : Type} [DecidableEq D] {digest : BitVec w → D}
    (unique : ∀ a b, digest a = digest b → a = b) {listed p : Parts w}
    (ok : sound digest listed p = true) : p = listed := by
  simp only [sound, decide_eq_true_eq] at ok
  obtain ⟨p1, p2, p3⟩ := p
  obtain ⟨l1, l2, l3⟩ := listed
  simp only [Parts.mk.injEq]
  exact ⟨unique _ _ ok.1, unique _ _ ok.2.1, unique _ _ ok.2.2⟩

-- An honest person's app releases a share only after the full wait, once they
-- recognised the owner and nobody they contacted objected.
structure Case where
  asked : Nat
  wait : Nat
  recognised : Bool
  objected : Bool

def mayRelease (c : Case) (now : Nat) : Bool :=
  decide (c.asked + c.wait ≤ now) && c.recognised && !c.objected

-- Who can hand over a share now. A dishonest person needs no reason.
abbrev Gives (dishonest : Person → Bool) (cases_ : Person → Case) (now : Nat) (x : Person) : Prop :=
  dishonest x = true ∨ mayRelease (cases_ x) now = true

-- With at most one dishonest person, every recovery passed an honest one who
-- waited, recognised the owner and heard no objection.
theorem honestCheck {dishonest : Person → Bool} {cases_ : Person → Case} {now : Nat} {x y : Person}
    (ne : x ≠ y) (atMostOne : ∀ a b, dishonest a = true → dishonest b = true → a = b)
    (first : Gives dishonest cases_ now x) (second : Gives dishonest cases_ now y) :
    ∃ z, (z = x ∨ z = y) ∧ (cases_ z).asked + (cases_ z).wait ≤ now ∧
      (cases_ z).recognised = true ∧ (cases_ z).objected = false := by
  have use {z : Person} (h : mayRelease (cases_ z) now = true) :
      (cases_ z).asked + (cases_ z).wait ≤ now ∧ (cases_ z).recognised = true ∧
        (cases_ z).objected = false := by
    simpa [mayRelease, and_assoc] using h
  rcases first with bad | good
  · rcases second with worse | good
    · exact absurd (atMostOne _ _ bad worse) ne
    · exact ⟨y, .inr rfl, use good⟩
  · exact ⟨x, .inl rfl, use good⟩

-- Attack that succeeds: two dishonest people need no wait and leave no trace.
theorem twoTogether {dishonest : Person → Bool} {cases_ : Person → Case} {x y : Person}
    (first : dishonest x = true) (second : dishonest y = true) :
    Gives dishonest cases_ 0 x ∧ Gives dishonest cases_ 0 y := ⟨.inl first, .inl second⟩

-- Shares of an old root say nothing useful about the next one.
theorem oldSharesMiss {old new a b : BitVec w} (changed : old ≠ new) :
    join (deal old a b) ≠ new := by rwa [joins]

-- Business preset. Part i is withheld from exactly the pair at position i.
-- The list uses zero-based indices for the five people in ID order.
def businessPairs : List (Fin 5 × Fin 5) :=
  [(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)]

def holds (x : Fin 5) (pair : Fin 5 × Fin 5) : Bool :=
  x != pair.1 && x != pair.2

-- Enumerate all five people, all pairs and all triples in sorted order.
set_option maxRecDepth 4096 in
theorem businessCoverage :
    businessPairs.length = 10 ∧
    (∀ x, (businessPairs.filter (holds x)).length = 6) ∧
    (∀ x y : Fin 5, x < y →
      (businessPairs.filter fun p => holds x p || holds y p).length = 9) ∧
    (∀ x y z : Fin 5, x < y → y < z →
      businessPairs.all (fun p => holds x p || holds y p || holds z p) = true) := by
  decide

-- Once all ten distinct parts are present, the first nine cancel the mask
-- applied to the last part. This claim is independent of the part bytes.
theorem businessJoin (root : BitVec w) (parts : List (BitVec w)) :
    let mask := parts.foldl (· ^^^ ·) 0
    mask ^^^ (root ^^^ mask) = root := by
  intro mask
  ext i h
  simp only [BitVec.getElem_xor]
  cases root[i] <;> cases mask[i] <;> rfl

end Vaults.Trustees
