import Vaults.Placement

namespace Vaults.Deletion
open Placement

-- The owner chooses the duration in trusted clock units. Only the minimum
-- content needed to recreate a record is saved. Permissions are excluded.
def save (p : Payload) (deadline : Int) : Saved :=
  ⟨deadline,p.security.value,p.security.destination,p.security.account,
   p.security.keyMaterial,p.metadata⟩

def content (x : Saved) (newPolicy : Nat) : Payload :=
  ⟨⟨x.value,x.destination,x.account,newPolicy,x.keyMaterial⟩,x.metadata⟩

def discard (a : Archive) (k : RecordId) :=
  a.bin.filter (fun row => row.1 != k)

def sweep (s : Index) (now : Int) : Index :=
  {s with archive := {s.archive with bin := s.archive.bin.filter (fun row => decide (now < row.2.expires))}}

def retire (s : Index) (k : RecordId) (p : Payload) (now : Int) (keep : Nat) : Index :=
  let rest := discard s.archive k
  let bin := if keep = 0 then rest else (k,save p (now + keep)) :: rest
  {s with
    rows := without s.rows k
    archive := {s.archive with retired := k :: s.archive.retired, bin := bin}}

-- Conditional deletion prevents an old command from deleting a newer row.
def remove (s : Index) (k : RecordId) (expected : Nat) (now : Int) (keep : Nat) :
    Option Index :=
  if locate s k = some expected ∧ k ∉ s.archive.retired then
    (Placement.read s k).map (fun e => retire s k e.payload now keep)
  else none

def link (s : Index) (src dst : RecordId) : Index :=
  {s with archive := {s.archive with
    bin := discard s.archive src
    lineage := s.archive.lineage ++ [(src,dst)]}}

-- The source remains retired even when restoration succeeds. Consume its
-- retained copy only after a fresh destination has been allocated.
def restore (s : Index) (src dst : RecordId) (now : Int) (policy : Nat)
    (pool : List Nat) : Option Index :=
  match s.archive.bin.lookup src with
  | none => none
  | some x =>
    if src ∈ s.archive.retired ∧ dst ∉ s.archive.retired ∧
        Placement.read s dst = none ∧ now < x.expires then
      (put s dst none (content x policy) pool).map (fun i => link i src dst)
    else none

variable {s t : Index} {k dst : RecordId} {now : Int} {keep expected policy : Nat}
  {pool : List Nat}

theorem removed (ok : remove s k expected now keep = some t) :
    locate s k = some expected ∧ k ∉ s.archive.retired ∧
    ∃ e, Placement.read s k = some e ∧ t = retire s k e.payload now keep := by
  unfold remove at ok
  split at ok
  · rename_i h
    obtain ⟨e,found,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1,h.2,e,found,rfl⟩
  · contradiction

theorem inactive (ok : remove s k expected now keep = some t) :
    Placement.read t k = none ∧ locate t k = none ∧ k ∈ t.archive.retired := by
  obtain ⟨_,_,_,_,rfl⟩ := removed ok
  simp [retire,Placement.read,records,locate,without,List.lookup_eq_none_iff]
  grind

theorem stillValid (valid : Valid s) (ok : remove s k expected now keep = some t) :
    Valid t := by
  obtain ⟨_,_,_,_,rfl⟩ := removed ok
  have sub : (without s.rows k).Sublist s.rows := List.filter_sublist
  have ids := sub.map Prod.snd
  exact ⟨valid.1.sublist ids,ids.subset.trans valid.2.1,
    valid.2.2.sublist ((sub.map Prod.fst).map Prod.fst)⟩

theorem otherRecord (ok : remove s k expected now keep = some t)
    (j : RecordId) (diff : j ≠ k) : Placement.read t j = Placement.read s j := by
  obtain ⟨_,_,_,_,rfl⟩ := removed ok
  simp only [retire,Placement.read,records]
  induction s.rows with
  | nil => rfl
  | cons row rs ih =>
    rcases row with ⟨⟨key,value⟩,slot⟩
    by_cases h : key = k
    · have ne : (j == k) = false := by simp [diff]
      simpa [without,h,List.lookup_cons,ne] using ih
    · by_cases same : j = key
      · simp [without,h,same]
      · have ne : (j == key) = false := by simp [same]
        simpa [without,h,List.lookup_cons,ne] using ih

theorem discarded (a : Archive) (id : RecordId) : (discard a id).lookup id = none := by
  simp [discard,List.lookup_eq_none_iff]
  grind

theorem immediate (ok : remove s k expected now 0 = some t) :
    t.archive.bin.lookup k = none := by
  obtain ⟨_,_,_,_,rfl⟩ := removed ok
  simp [retire,discarded]

theorem sweepBound (s : Index) (now : Int) :
    ∀ row ∈ (sweep s now).archive.bin, now < row.2.expires := by
  simp [sweep]

theorem deadline (ok : remove s k expected now keep = some t)
    (later : Int) (late : now + keep ≤ later) :
    restore t k dst later policy pool = none := by
  obtain ⟨_,_,_,_,rfl⟩ := removed ok
  by_cases z : keep = 0
  · simp [restore,retire,z,discarded]
  · simp [restore,retire,z,save,Int.not_lt.mpr late]

theorem restored (ok : restore s k dst now policy pool = some t) :
    k ∈ s.archive.retired ∧ dst ∉ s.archive.retired ∧ Placement.read s dst = none ∧
    ∃ x i, s.archive.bin.lookup k = some x ∧ now < x.expires ∧
      put s dst none (content x policy) pool = some i ∧ t = link i k dst := by
  unfold restore at ok
  split at ok
  · contradiction
  · rename_i x found
    split at ok
    · rename_i h
      obtain ⟨i,wrote,rfl⟩ := Option.map_eq_some_iff.mp ok
      exact ⟨h.1,h.2.1,h.2.2.1,x,i,found,h.2.2.2,wrote,rfl⟩
    · contradiction

theorem freshCopy (ok : restore s k dst now policy pool = some t) :
    k ≠ dst ∧ t.archive.retired = s.archive.retired ∧
    t.archive.lineage = s.archive.lineage ++ [(k,dst)] ∧
    ∃ x addr, s.archive.bin.lookup k = some x ∧
      Placement.read t dst = some ⟨content x policy,1,1⟩ ∧
      locate t dst = some addr ∧ addr ∉ s.used := by
  obtain ⟨gone,fresh,absent,x,i,found,_,wrote,rfl⟩ := restored ok
  obtain ⟨value,addr,loc,free⟩ := retrievable wrote
  rw [absent] at value
  have ne : k ≠ dst := fun eq => fresh (eq ▸ gone)
  obtain ⟨_,_,rfl⟩ := placed wrote
  exact ⟨ne,rfl,rfl,x,addr,found,value,loc,free⟩

theorem consumed (ok : restore s k dst now policy pool = some t) :
    t.archive.bin.lookup k = none := by
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := restored ok
  exact discarded _ _

theorem cannotRetry (ok : restore s k dst now policy pool = some t)
    (another : RecordId) (later : Int) (pol : Nat) (candidates : List Nat) :
    restore t k another later pol candidates = none := by simp [restore,consumed ok]

end Vaults.Deletion
