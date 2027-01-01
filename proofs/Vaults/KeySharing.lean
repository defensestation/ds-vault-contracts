import Vaults.Agility

namespace Vaults.KeySharing
open ProviderContracts Placement

-- Each recipient token is a verified key pin. A distribution key belongs to
-- one scope and generation. Neither a folder ID nor a directory key can wrap.
inductive Recipient where
  | pin (fingerprint : Nat)
  | group (scope : Scope) (id generation : Nat)
deriving DecidableEq

structure Version where
  scope : Scope
  locker : Nat
  id : RecordId
  revision : Nat
  suite : Nat
  material : Nat
deriving DecidableEq

inductive Value where
  | sealed (commitment : Nat)
  | handle (provider reference : Nat)
deriving DecidableEq

-- Verified private catalog. The host authenticates the kind and locker
-- alongside each payload. A protected handle is never a data-key grant.
structure Catalog where
  scope : Scope
  suite : Nat
  index : Index
  describe : RecordId → Option (Nat × Value)

def current (c : Catalog) (k : RecordId) : Option Version := do
  let e ← Placement.read c.index k
  let (locker,.sealed commitment) ← c.describe k | none
  guard (commitment = e.payload.security.value)
  return ⟨c.scope,locker,k,e.securityRevision,c.suite,e.payload.security.keyMaterial⟩

structure Envelope where
  recipient : Recipient
  version : Version
deriving DecidableEq

def localRecipient (s : Scope) : Recipient → Bool
  | .pin _ => true
  | .group t .. => decide (t = s)

-- This is the explicit writer action, independent of displaying a folder.
-- The signed request lists the exact selected versions and recipient.
def issue (c : Catalog) (toKey : Recipient) (selected : List Version)
    (writerVerified : Bool) : Option (List Envelope) :=
  if writerVerified && localRecipient c.scope toKey && !selected.isEmpty &&
     decide selected.Nodup &&
     selected.all (fun v => decide (current c v.id = some v)) then
    some (selected.map (Envelope.mk toKey))
  else none

-- If an application uses a saved directory selection, bind the current
-- directory version and check each direct link again at commit.
def snapshot (c : Catalog) (d : Collections.Directory) (expected folder : Nat)
    (toKey : Recipient) (selected : List Version) (writerVerified : Bool) :=
  if d.version = expected ∧
      selected.all (fun v => decide (v.id ∈ Collections.resolve c.index d folder)) then
    issue c toKey selected writerVerified
  else none

theorem exactSelection {c : Catalog} {r : Recipient} {vs : List Version} {ok : Bool}
    {out : List Envelope} (h : issue c r vs ok = some out) :
    ok = true ∧ localRecipient c.scope r = true ∧ out = vs.map (Envelope.mk r) ∧
    ∀ e ∈ out, e.recipient = r ∧ e.version ∈ vs ∧ current c e.version.id = some e.version := by
  unfold issue at h
  split at h
  · rename_i good
    simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at good
    cases h
    refine ⟨good.1.1.1.1, good.1.1.1.2, rfl, ?_⟩
    intro e he
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp he
    exact ⟨rfl,hv,good.2 v hv⟩
  · contradiction

theorem handleExcluded {c : Catalog} {r : Recipient} {vs : List Version} {ok : Bool}
    {out : List Envelope} (h : issue c r vs ok = some out) (k : RecordId)
    (l p ref : Nat) (protectedKey : c.describe k = some (l,.handle p ref)) :
    ∀ e ∈ out, e.version.id ≠ k := by
  intro e he eq
  have found := ((exactSelection h).2.2.2 e he).2.2
  rw [eq] at found
  cases hread : Placement.read c.index k <;> simp [current,hread,protectedKey] at found

theorem explicitLinks {c : Catalog} {d : Collections.Directory} {n f : Nat}
    {r : Recipient} {vs : List Version} {ok : Bool} {out : List Envelope}
    (h : snapshot c d n f r vs ok = some out) :
    d.version = n ∧ ∀ e ∈ out, e.version.id ∈ Collections.resolve c.index d f ∧
      e.recipient = r ∧ current c e.version.id = some e.version := by
  unfold snapshot at h
  split at h
  · rename_i check
    refine ⟨check.1,?_⟩
    intro e he
    obtain ⟨toKey,member,live⟩ := (exactSelection h).2.2.2 e he
    exact ⟨of_decide_eq_true (List.all_eq_true.mp check.2 _ member),toKey,live⟩
  · contradiction

-- Unbounded symbolic adversary over the entire retained envelope archive.
-- Ideal cryptographic primitives and independently generated purpose keys.
inductive Key where
  | reader (r : Recipient)
  | data (v : Version)
  | writer (s : Scope)
  | directory (s : Scope)
deriving DecidableEq

inductive Knows (copies : List Key) (archive : List Envelope) : Key → Prop where
  | leaked {k} : k ∈ copies → Knows copies archive k
  | unwrap {r v} : Knows copies archive (.reader r) → ⟨r,v⟩ ∈ archive →
      Knows copies archive (.data v)

variable {copies : List Key} {archive : List Envelope}

theorem readerSource {r : Recipient} (h : Knows copies archive (.reader r)) :
    Key.reader r ∈ copies := by cases h with | leaked h => exact h

theorem writerIsolation {s : Scope} (h : Knows copies archive (.writer s)) :
    Key.writer s ∈ copies := by cases h with | leaked h => exact h

theorem dataAccess (v : Version) :
    Knows copies archive (.data v) ↔ Key.data v ∈ copies ∨
      ∃ r, Key.reader r ∈ copies ∧ Envelope.mk r v ∈ archive := by
  constructor
  · intro h
    cases h with
    | leaked h => exact .inl h
    | unwrap haveKey edge => exact .inr ⟨_,readerSource haveKey,edge⟩
  · rintro (h | ⟨_,h,edge⟩)
    · exact .leaked h
    · exact .unwrap (.leaked h) edge

theorem directoryAlone (s : Scope) (v : Version) (all : List Envelope) :
    ¬ Knows [.directory s] all (.data v) := by simp [dataAccess]

theorem futureExcluded (v : Version) (fresh : Key.data v ∉ copies)
    (cut : ∀ r, Key.reader r ∈ copies → Envelope.mk r v ∉ archive) :
    ¬ Knows copies archive (.data v) := by
  rw [dataAccess]
  rintro (h | ⟨r,held,edge⟩)
  · exact fresh h
  · exact cut r held edge

theorem retainedCopy (r : Recipient) (v : Version) (more : List Envelope) :
    Knows [.reader r] (⟨r,v⟩ :: more) (.data v) :=
  .unwrap (r := r) (.leaked (by simp)) (by simp)

end Vaults.KeySharing
