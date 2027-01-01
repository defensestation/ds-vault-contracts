namespace Vaults.Passkey

-- A host is its labels from the right, so login.bank.example is
-- ["example", "bank", "login"]. A site covers itself and hosts under it.
abbrev Host := List String

structure Origin where
  secure : Bool -- https
  host : Host
deriving DecidableEq

structure Key where
  site : Host
  credential : Nat
  user : Nat
  secret : Nat
  prf : Nat
deriving DecidableEq

structure Item where
  key : Key
  names : String × String
deriving DecidableEq

structure Request where
  site : Host
  origin : Origin
  challenge : Nat
  approved : Bool -- the person acted outside the page, for this request
  verified : Bool -- the person proved who they are, for this request

-- What a website receives. It holds a signature by `signer`, never the secret.
structure Assertion where
  site : Host
  origin : Origin
  challenge : Nat
  verified : Bool
  signer : Nat -- credential ID
deriving DecidableEq

abbrev Allowed (x : Item) (q : Request) : Prop :=
  q.site = x.key.site ∧ q.origin.secure = true ∧ x.key.site <+: q.origin.host ∧
  x.key.site ≠ [] ∧ q.approved = true

def sign (x : Item) (q : Request) : Option Assertion :=
  if Allowed x q then some ⟨x.key.site, q.origin, q.challenge, q.verified, x.key.credential⟩
  else none

variable {x : Item} {q : Request} {a : Assertion}

theorem allowed (ok : sign x q = some a) : Allowed x q := by
  unfold sign at ok
  split at ok
  · assumption
  · contradiction

-- A signature is only made for the saved site or a host under it, over https.
theorem onlyOwnSite (ok : sign x q = some a) :
    a.site = x.key.site ∧ a.origin.secure = true ∧ x.key.site <+: a.origin.host := by
  have h := allowed ok
  simp only [sign, if_pos h, Option.some.injEq] at ok
  subst ok
  exact ⟨rfl, h.2.1, h.2.2.1⟩

-- The page can't sign in by itself, and can't claim that the person was checked.
theorem needsPerson (ok : sign x q = some a) : q.approved = true ∧ a.verified = q.verified := by
  have h := allowed ok
  simp only [sign, if_pos h, Option.some.injEq] at ok
  subst ok
  exact ⟨h.2.2.2.2, rfl⟩

-- A website that checks the challenge and origin accepts no other answer.
theorem oneRequest {y : Item} {p : Request} (first : sign x q = some a)
    (second : sign y p = some a) : q.challenge = p.challenge ∧ q.origin = p.origin := by
  have h := allowed first
  have k := allowed second
  simp only [sign, if_pos h, Option.some.injEq] at first
  simp only [sign, if_pos k, Option.some.injEq] at second
  subst first
  simp only [Assertion.mk.injEq] at second
  exact ⟨second.2.2.1.symm, second.2.1.symm⟩

-- Attack that succeeds: a hostile browser reports the real site for a request
-- that a fake page made. Nothing the vault sees can reveal it.
theorem lyingBrowser (own : x.key.site ≠ []) (challenge : Nat) :
    (sign x ⟨x.key.site, ⟨true, x.key.site⟩, challenge, true, true⟩).isSome := by
  simp [sign, Allowed, own]

-- Ways an item can leave the key holder. Sharing and export hand over a copy.
inductive Use where
  | open | fill | deliver | sign | share | export
deriving DecidableEq

inductive Actor where
  | person
  | application
deriving DecidableEq

def permitted : Actor → Use → Bool
  | .person, .sign | .person, .share | .person, .export => true
  | _, _ => false

theorem applicationsNever (u : Use) : permitted .application u = false := by cases u <;> rfl

theorem copiesOnlyByChoice {by_ : Actor} {u : Use} (ok : permitted by_ u = true) :
    by_ = .person ∧ (u = .sign ∨ u = .share ∨ u = .export) := by
  cases by_ <;> cases u <;> simp_all [permitted]

-- Any number of accepted edits leaves the key and its site alone.
def edit (x y : Item) : Item := if y.key = x.key then y else x

theorem keyNeverChanges (x : Item) (edits : List Item) : (edits.foldl edit x).key = x.key := by
  induction edits generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons, ih]
    unfold edit
    split <;> simp_all

-- The website hears about a new passkey only after the vault holds it.
def register (vault : List Item) (x : Item) (saved : Bool) : List Item × Option Nat :=
  if saved then (x :: vault, some x.key.credential) else (vault, none)

theorem savedFirst {vault : List Item} {x : Item} {saved : Bool} {id : Nat}
    (told : (register vault x saved).2 = some id) :
    ∃ y ∈ (register vault x saved).1, y.key.credential = id := by
  cases saved with
  | false => simp [register] at told
  | true => exact ⟨x, by simp [register], by simpa [register] using told⟩

-- Website data and payments. `small` and `pays` are fixed when the passkey is
-- made. `large` can be replaced by the website in an approved sign-in.
structure Full where
  item : Item
  small : Option Nat
  large : Option Nat
  pays : Bool
deriving DecidableEq

def readData (x : Full) (q : Request) : Option (Assertion × Option Nat × Option Nat) :=
  (sign x.item q).map fun a => (a, x.small, x.large)

-- Website data leaves only with an approved sign-in to the passkey's own site.
theorem dataOnlyOwnSite {x : Full} {r : Assertion × Option Nat × Option Nat}
    (ok : readData x q = some r) :
    q.approved = true ∧ r.1.site = x.item.key.site ∧ x.item.key.site <+: q.origin.host := by
  unfold readData at ok
  cases h : sign x.item q with
  | none => simp [h] at ok
  | some a =>
    simp only [h, Option.map_some, Option.some.injEq] at ok
    subst ok
    have g := allowed h
    exact ⟨g.2.2.2.2, (onlyOwnSite h).1, g.2.2.1⟩

-- The website hears "written" only if the vault saved the new data.
def writeData (x : Full) (q : Request) (new : Nat) (saved : Bool) : Full × Option (Assertion × Bool) :=
  match sign x.item q with
  | none => (x, none)
  | some a => if saved then ({x with large := some new}, some (a, true)) else (x, some (a, false))

theorem writtenMeansSaved {x : Full} {new : Nat} {saved : Bool}
    (told : (writeData x q new saved).2 = some (a, true)) :
    (writeData x q new saved).1.large = some new := by
  unfold writeData at told ⊢
  cases h : sign x.item q <;> cases saved <;> simp_all

theorem writeKeepsTheRest (x : Full) (q : Request) (new : Nat) (saved : Bool) :
    (writeData x q new saved).1.item = x.item ∧ (writeData x q new saved).1.small = x.small ∧
      (writeData x q new saved).1.pays = x.pays := by
  unfold writeData
  cases sign x.item q <;> cases saved <;> simp

structure Terms where
  payee : String
  amount : Nat
  currency : String
  account : String
deriving DecidableEq

structure Payment where
  site : Host
  shop : Origin
  challenge : Nat
  terms : Terms
  shown : Terms -- what the person saw
  approved : Bool
  verified : Bool

-- Everything that a passkey can sign. A payment is another type of message.
inductive Signed where
  | signIn (a : Assertion)
  | payment (site : Host) (shop : Origin) (challenge : Nat) (terms : Terms) (signer : Nat)
deriving DecidableEq

def confirm (x : Full) (p : Payment) : Option Signed :=
  if x.pays = true ∧ p.site = x.item.key.site ∧ p.shop.secure = true ∧ p.shown = p.terms ∧
      p.approved = true ∧ p.verified = true
  then some (.payment p.site p.shop p.challenge p.terms x.item.key.credential) else none

-- A confirmed payment was shown exactly as it is signed, to a verified person,
-- and the passkey was made for payments.
theorem paidAsShown {x : Full} {p : Payment} {s : Signed} (ok : confirm x p = some s) :
    s = .payment x.item.key.site p.shop p.challenge p.shown x.item.key.credential ∧
      p.approved = true ∧ p.verified = true ∧ x.pays = true := by
  unfold confirm at ok
  split at ok
  · rename_i h
    simp only [Option.some.injEq] at ok
    subst ok
    exact ⟨by rw [h.2.1, h.2.2.2.1], h.2.2.2.2.1, h.2.2.2.2.2, h.1⟩
  · contradiction

-- A shop may ask from any address, but what it gets never works as a sign-in.
theorem paymentNeverSignsIn {x : Full} {p : Payment} {s : Signed} (ok : confirm x p = some s)
    (b : Assertion) : s ≠ .signIn b := by
  rw [(paidAsShown ok).1]
  simp

-- A confirmation fits one shop, one request and one set of terms.
theorem onePayment {x y : Full} {p r : Payment} {s : Signed} (first : confirm x p = some s)
    (second : confirm y r = some s) :
    p.shop = r.shop ∧ p.challenge = r.challenge ∧ p.shown = r.shown := by
  have h := (paidAsShown first).1.symm.trans (paidAsShown second).1
  simp only [Signed.payment.injEq] at h
  exact ⟨h.2.1, h.2.2.1, h.2.2.2.1⟩

-- Lookalike hosts and parents fall outside the site.
example : ["example", "bank"] <+: ["example", "bank", "login"] := by decide
example : ¬ ["example", "bank"] <+: ["example", "evil-bank"] := by decide
example : ¬ ["example", "bank"] <+: ["test", "evil", "example", "bank"] := by decide
example : ¬ ["example", "bank"] <+: ["example"] := by decide

end Vaults.Passkey
