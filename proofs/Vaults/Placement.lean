import Vaults.LockerIdentity
import Vaults.Counters

namespace Vaults.Placement
open Runtime LockerIdentity

-- One private index per vault. Tokens are symbolic labels with equality
-- only. The external host supplies independent, opaque record identifiers.
structure RecordId where
  token : Id
deriving DecidableEq

-- All fields on which use or authorization depends belong here. These
-- are trusted symbolic commitments to the effective context of a record.
structure Security where
  value : Id
  destination : Id := 0
  account : Id := 0
  policy : Id := 0
  keyMaterial : Id := 0
deriving DecidableEq

structure Payload where
  security : Security
  metadata : Id  -- display-only fields, never consulted for dispatch
deriving DecidableEq

-- Neither revision is an input to put. Each starts at one.
structure Entry where
  payload : Payload
  securityRevision : Nat
  metadataRevision : Nat
deriving DecidableEq

def revise (strict : Bool) (v : Payload) : Option Entry → Entry
  | none => ⟨v,1,1⟩
  | some old =>
    let changed := v.metadata ≠ old.payload.metadata
    ⟨v, if v.security ≠ old.payload.security ∨ (strict = true ∧ changed)
         then old.securityRevision + 1 else old.securityRevision,
      if changed then old.metadataRevision + 1 else old.metadataRevision⟩

-- Private deletion state participates in exact snapshot comparison.
-- No grant, ticket, client binding or authorization policy is retained here.
structure Saved where
  expires : Int
  value : Id
  destination : Id
  account : Id
  keyMaterial : Id
  metadata : Id
deriving DecidableEq

structure Archive where
  retired : List RecordId := []
  bin : List (RecordId × Saved) := []
  lineage : List (RecordId × RecordId) := []
deriving DecidableEq

abbrev Row := (RecordId × Entry) × Id
structure Index where
  rows : List Row := []
  used : List Id := []
  strict : Bool := false  -- vault policy fixed at initialization
  archive : Archive := {}
deriving DecidableEq

def records (s : Index) := s.rows.map Prod.fst
def slots (s : Index) := s.rows.map Prod.snd
def read (s : Index) (k : RecordId) := (records s).lookup k
def revision (s : Index) (k : RecordId) := (read s k).map Entry.securityRevision
def locate (s : Index) (k : RecordId) := (s.rows.map fun r => (r.1.1,r.2)).lookup k

def Valid (s : Index) : Prop :=
  (slots s).Nodup ∧ slots s ⊆ s.used ∧ ((records s).map Prod.fst).Nodup

theorem empty : Valid {} := by simp [Valid, slots, records]

def without (rows : List Row) (k : RecordId) := rows.filter fun r => r.1.1 != k

def fits (entry : Entry) : Bool :=
  decide (entry.securityRevision ≤ Counters.limit ∧ entry.metadataRevision ≤ Counters.limit)

-- The expected address is a conditional write token. None means create.
def put (s : Index) (k : RecordId) (expected : Option Id) (value : Payload) (pool : List Id) :
    Option Index := do
  let entry := revise s.strict value (read s k)
  guard (locate s k = expected ∧ fits entry = true ∧ k ∉ s.archive.retired)
  let x ← choose s.used pool
  return ⟨((k,entry),x) :: without s.rows k, x :: s.used, s.strict, s.archive⟩

theorem stale (s : Index) (k : RecordId) (e : Option Id) (v : Payload) (pool : List Id)
    (h : locate s k ≠ e) : put s k e v pool = none := by simp [put, guard, failure, h]

variable {s t : Index} {k : RecordId} {e : Option Id} {v : Payload} {pool : List Id}

theorem placed (h : put s k e v pool = some t) :
    ∃ x, x ∉ s.used ∧ t = ⟨((k,revise s.strict v (read s k)),x) :: without s.rows k, x :: s.used, s.strict, s.archive⟩ := by
  cases c : choose s.used pool with
  | none => simp [put,guard, failure,c] at h
  | some x =>
    by_cases eq : locate s k = e ∧ fits (revise s.strict v (read s k)) = true ∧ k ∉ s.archive.retired <;>
      simp [put, guard, failure, eq, c] at h
    exact ⟨x, (fresh c).2, h.symm⟩

theorem retiredDenied (gone : k ∈ s.archive.retired) :
    put s k e v pool = none := by simp [put,guard,failure,gone]

theorem retrievable (ok : put s k e v pool = some t) :
    read t k = some (revise s.strict v (read s k)) ∧ ∃ x, locate t k = some x ∧ x ∉ s.used := by
  obtain ⟨x,free,rfl⟩ := placed ok
  simp [read, records, locate, free]

theorem duplicateCreate {x : Id} (present : locate s k = some x) :
    put s k none v pool = none :=
  stale _ _ _ _ _ (by simp [present])

theorem metadataUpdate (valid : Valid s) {old : Entry} {x tag : Id}
    (before : read s k = some old) (atSlot : locate s k = some x)
    (ok : put s k (some x) {old.payload with metadata := tag} pool = some t) :
    (read t k).map (fun row => row.payload.security) = (read s k).map (fun row => row.payload.security) ∧
    (read t k).map (fun row => row.payload.metadata) = some tag ∧ locate t k ≠ locate s k := by
  obtain ⟨readback,y,now,free⟩ := retrievable ok
  have used : x ∈ slots s := by
    obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp atSlot
    have hit : (k,x) ∈ s.rows.map (fun row => (row.1.1,row.2)) := by rw [eq]; simp
    obtain ⟨a,ha,pair⟩ := List.mem_map.mp hit
    exact List.mem_map.mpr ⟨a,ha,(Prod.mk.inj pair).2⟩
  have ne : y ≠ x := fun same => free (same.symm ▸ valid.2.1 used)
  simp [readback,before,now,atSlot,ne,revise]

theorem overflowRefused (bad : fits (revise s.strict v (read s k)) = false) :
    put s k e v pool = none := by simp [put,guard,failure,bad]

theorem revisions {old : Entry} (prior : read s k = some old)
    (ok : put s k e v pool = some t) :
    revision t k = some (if v.security ≠ old.payload.security ∨
        (s.strict = true ∧ v.metadata ≠ old.payload.metadata)
      then old.securityRevision + 1 else old.securityRevision) ∧
    (read t k).map Entry.metadataRevision = some (if v.metadata ≠ old.payload.metadata
      then old.metadataRevision + 1 else old.metadataRevision) := by
  rw [revision, (retrievable ok).1, prior]
  exact ⟨rfl,rfl⟩

theorem unaffected (ok : put s k e v pool = some t) (j : RecordId) (diff : j ≠ k) :
    read t j = read s j ∧ locate t j = locate s j := by
  obtain ⟨x,_,rfl⟩ := placed ok
  have different : (j == k) = false := by simp [diff]
  simp [read, records, locate, List.lookup_cons, different]
  induction s.rows with
  | nil => simp [without]
  | cons r rs ih =>
    rcases r with ⟨⟨key,value⟩,slot⟩
    by_cases h : key = k
    · simpa [without, h, List.lookup_cons, different] using ih
    · by_cases same : j = key
      · simp [without,h,same]
      · have ne : (j == key) = false := by simp [same]
        simpa [without,h,List.lookup_cons,ne] using ih

theorem consistent (valid : Valid s) (ok : put s k e v pool = some t) :
    Valid t ∧ s.used ⊆ t.used := by
  obtain ⟨x,free,rfl⟩ := placed ok
  have sub : (without s.rows k).Sublist s.rows := List.filter_sublist
  have ids := sub.map Prod.snd
  have keys := (sub.map Prod.fst).map Prod.fst
  refine ⟨⟨List.nodup_cons.mpr ⟨fun h => free (valid.2.1 (ids.subset h)),
    valid.1.sublist ids⟩, ?_, List.nodup_cons.mpr ⟨?_,valid.2.2.sublist keys⟩⟩, ?_⟩
  · intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · simp
    · exact List.mem_cons.mpr (.inr (valid.2.1 (ids.subset h)))
  · simp [without, List.mem_map]
  · intro a ha
    exact List.mem_cons.mpr (.inr ha)

theorem oneKeyPerAddress {a b : Row} (valid : Valid s) (ha : a ∈ s.rows)
    (hb : b ∈ s.rows) (same : a.2 = b.2) : a.1.1 = b.1.1 := by
  let agrees := fun x y : Row => x.2 = y.2 → x.1.1 = y.1.1
  have diff := List.pairwise_map.mp valid.1
  have fwd : s.rows.Pairwise agrees := diff.imp (fun ne eq => False.elim (ne eq))
  have rev : s.rows.Pairwise (flip agrees) := diff.imp (fun ne eq => False.elim (ne eq.symm))
  exact List.Pairwise.forall_of_forall_of_flip (fun _ _ _ => rfl) fwd rev ha hb same

theorem withoutAddress {x : Id} (valid : Valid s) (previous : locate s k = some x) :
    x ∈ s.used ∧ x ∉ (without s.rows k).map Prod.snd := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp previous
  have entry : (k,x) ∈ s.rows.map (fun row => (row.1.1,row.2)) := by rw [eq]; simp
  obtain ⟨a,ha,pair⟩ := List.mem_map.mp entry
  have key := (Prod.mk.inj pair).1
  have slot := (Prod.mk.inj pair).2
  have used : x ∈ s.used := valid.2.1 (List.mem_map.mpr ⟨a,ha,slot⟩)
  refine ⟨used, ?_⟩
  intro hit
  obtain ⟨b,hb,bslot⟩ := List.mem_map.mp hit
  obtain ⟨h,ne⟩ := List.mem_filter.mp hb
  have impossible := (oneKeyPerAddress valid h ha (bslot.trans slot.symm)).trans key
  simp [impossible] at ne

theorem retirePrevious {x : Id} (valid : Valid s) (previous : locate s k = some x)
    (ok : put s k e v pool = some t) : x ∈ t.used ∧ x ∉ slots t := by
  obtain ⟨used,absent⟩ := withoutAddress valid previous
  obtain ⟨y,free,rfl⟩ := placed ok
  refine ⟨List.mem_cons.mpr (.inr used), ?_⟩
  intro hit
  rcases List.mem_cons.mp hit with same | more
  · change x = y at same
    exact free (same ▸ used)
  · exact absent more

-- All records are readdressed in one transaction. Rejected pools leave
-- callers with their original index. Used addresses stay reserved.
def rotate (s : Index) (pools : List (List Id)) : Option Index := do
  guard (pools.length = s.rows.length)
  let ids ← allocate s.used pools
  return ⟨(records s).zip ids, ids ++ s.used, s.strict, s.archive⟩

theorem rotated {pools : List (List Id)} (ok : rotate s pools = some t) :
    records t = records s ∧ (slots t).Nodup ∧
    (∀ x ∈ slots t, x ∉ s.used) ∧ t.used = slots t ++ s.used := by
  by_cases len : pools.length = s.rows.length
  · cases c : allocate s.used pools with
    | none => simp [rotate,guard, len,c] at ok
    | some ids =>
      simp [rotate,guard, len,c] at ok
      subst t
      obtain ⟨size,nd,free⟩ := batch c
      have eq : ids.length = (records s).length := by simp [size,len,records]
      simp only [records,slots] at eq ⊢
      rw [List.map_fst_zip (Nat.le_of_eq eq.symm), List.map_snd_zip (Nat.le_of_eq eq)]
      exact ⟨rfl,nd,fun x h => (free x h).2,rfl⟩
  · simp [rotate,guard, failure,len] at ok

theorem archivePreserved {pools : List (List Id)} (ok : rotate s pools = some t) :
    t.archive = s.archive := by
  by_cases len : pools.length = s.rows.length
  · cases h : allocate s.used pools <;> simp [rotate,guard,len,h] at ok
    rw [← ok]
  · simp [rotate,guard,failure,len] at ok

theorem rotationValid {pools : List (List Id)} (valid : Valid s)
    (ok : rotate s pools = some t) : Valid t ∧ ∀ j, read t j = read s j := by
  obtain ⟨same,nd,_,used⟩ := rotated ok
  refine ⟨⟨nd, ?_, by rw [same]; exact valid.2.2⟩, by simp [read,same]⟩
  rw [used]
  simp

end Vaults.Placement
