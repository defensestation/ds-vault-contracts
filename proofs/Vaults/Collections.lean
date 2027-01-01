import Vaults.Conformance

namespace Vaults.Collections
open ProviderContracts Placement

-- Decrypted metadata inside a single authenticated vault scope. Numeric
-- tokens stand for opaque identifiers and labels in the portable examples.
structure Folder where
  id : Nat
  parent : Option Nat
  label : Nat
  links : List RecordId := []
deriving DecidableEq

abbrev Forest := List Folder

def find (fs : Forest) (id : Nat) := fs.find? (fun f => f.id == id)

-- Bound every parent walk even on adversarial input.
def depth (fs : Forest) : Nat → Option Nat → Option Nat
  | _, none => some 0
  | 0, some _ => none
  | n+1, some k => do
    let parent ← find fs k
    return (← depth fs n parent.parent) + 1

def rank (fs : Forest) (k : Nat) := depth fs fs.length (some k)

def ordered (fs : Forest) (f : Folder) : Bool :=
  match rank fs f.id, f.parent with
  | some _, none => true
  | some n, some p => (rank fs p).any (· < n)
  | none, _ => false

def valid (fs : Forest) : Bool :=
  decide (fs.map Folder.id).Nodup &&
    fs.all fun f => ordered fs f && decide f.links.Nodup

-- A child-to-ancestor path must strictly descend in rank.
inductive Path (fs : Forest) : Nat → Nat → Prop where
  | edge (f : Folder) (p : Nat) (here : f ∈ fs) (toParent : f.parent = some p) :
      Path fs f.id p
  | join {i j k} : Path fs i j → Path fs j k → Path fs i k

theorem decreasing {fs : Forest} (ok : valid fs = true) {i j} (h : Path fs i j) :
    ∃ a b, rank fs i = some a ∧ rank fs j = some b ∧ b < a := by
  induction h with
  | edge f p here link =>
    simp only [valid, Bool.and_eq_true,List.all_eq_true] at ok
    have o := (ok.2 f here).1
    cases a : rank fs f.id <;> cases b : rank fs p <;> simp [ordered,link,a,b] at o ⊢ <;> assumption
  | join _ _ l r =>
    obtain ⟨a,b,ha,hb,lt⟩ := l
    obtain ⟨c,d,hc,hd,lt'⟩ := r
    have eq := Option.some.inj (hb.symm.trans hc)
    exact ⟨a,d,ha,hd,by omega⟩

theorem acyclic {fs : Forest} (ok : valid fs = true) (i : Nat) : ¬ Path fs i i := by
  intro loop
  obtain ⟨a,b,ha,hb,lt⟩ := decreasing ok loop
  have eq := Option.some.inj (ha.symm.trans hb)
  omega

inductive Edit where
  | create (id : Nat) (parent : Option Nat) (label : Nat)
  | move (id : Nat) (parent : Option Nat)
  | rename (id label : Nat)
  | add (id record : Nat)
  | unlink (id record : Nat)
  | drop (id : Nat)
deriving DecidableEq

structure Directory where
  version : Nat := 0
  folders : Forest := []
  retired : List Nat := []
deriving DecidableEq

def replace (fs : Forest) (f : Folder) : Forest :=
  fs.map fun row => if row.id = f.id then f else row

def propose (d : Directory) (index : Index) (op : Edit) : Option Directory := do
  let fs := d.folders
  match op with
  | .create id parent label =>
    guard (id ∉ d.retired ∧ find fs id = none)
    return {d with folders := fs ++ [⟨id,parent,label,[]⟩]}
  | .move id parent =>
    let f ← find fs id
    return {d with folders := replace fs {f with parent}}
  | .rename id label =>
    let f ← find fs id
    return {d with folders := replace fs {f with label}}
  | .add id record =>
    let f ← find fs id
    guard (Placement.read index ⟨record⟩).isSome
    return {d with folders := replace fs {f with links := f.links ++ [⟨record⟩]}}
  | .unlink id record =>
    let f ← find fs id
    guard (RecordId.mk record ∈ f.links)
    return {d with folders := replace fs {f with links := f.links.erase ⟨record⟩}}
  | .drop id =>
    let f ← find fs id
    guard f.links.isEmpty
    return {d with folders := fs.filter (·.id != id), retired := id :: d.retired}

-- The caller has already authenticated the complete request and current head.
def edit (scope : Scope) (index : Index) (d : Directory) (claimed : Scope)
    (expected : Nat) (op : Edit) : Option Directory := do
  guard (claimed = scope ∧ expected = d.version)
  let next ← Counters.advance d.version
  let candidate ← propose d index op
  guard (valid candidate.folders)
  return {candidate with version := next}

theorem accepted {scope claimed : Scope} {index : Index} {d next : Directory}
    {n : Nat} {op : Edit} (h : edit scope index d claimed n op = some next) :
    claimed = scope ∧ n = d.version ∧ d.version < next.version ∧
    next.version ≤ Counters.limit ∧ valid next.folders = true := by
  by_cases good : claimed = scope ∧ n = d.version
  · cases adv : Counters.advance d.version with
    | none => simp [edit,guard,failure,good,adv] at h
    | some v =>
      cases prop : propose d index op with
      | none => simp [edit,guard,failure,good,adv,prop] at h
      | some c =>
        by_cases checked : valid c.folders = true
        · simp [edit,guard,good,adv,prop,checked] at h
          subst next
          exact ⟨good.1,good.2,(Counters.monotone adv).1,(Counters.monotone adv).2,checked⟩
        · simp [edit,guard,failure,good,adv,prop,checked] at h
  · simp [edit,guard,failure,good] at h

-- Deletion makes stale references inert. Never traverse private restore lineage.
def resolve (index : Index) (d : Directory) (id : Nat) : List RecordId :=
  match find d.folders id with
  | none => []
  | some f => f.links.filter fun k => (Placement.read index k).isSome

theorem liveOnly {index : Index} {d : Directory} {id : Nat} {k : RecordId}
    (h : k ∈ resolve index d id) : (Placement.read index k).isSome = true := by
  unfold resolve at h
  split at h
  · contradiction
  · exact (List.mem_filter.mp h).2

-- Composition with the managed owner. Erasing all folder actions leaves
-- the same owner state, including grants, archive and release history.
abbrev View := Conformance.State × Directory

inductive Action where
  | folder (scope : Scope) (expected : Nat) (op : Edit)
  | owner (op : Conformance.Command)

def step (s : View) : Action → View
  | .folder scope n op =>
    let a := s.1.vault
    (s.1, (edit a.host.clients.scope a.index s.2 scope n op).getD s.2)
  | .owner op => ((Conformance.step s.1 op).1,s.2)

def commands : Action → Option Conformance.Command
  | .folder .. => none
  | .owner op => some op

theorem independent (s : View) (ops : List Action) :
    (ops.foldl step s).1 = Conformance.run s.1 (ops.filterMap commands) := by
  induction ops generalizing s with
  | nil => rfl
  | cons action tail ih =>
    rw [List.foldl_cons, ih]
    cases action <;> rfl

end Vaults.Collections
