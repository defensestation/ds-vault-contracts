import Vaults.Collections

namespace Vaults.Agility
open Lifecycle ProviderContracts

-- Evidence comes from an independently authenticated evaluation of the
-- selected configuration. It cannot be supplied by the storage object.
inductive Path where
  | records | directory | sharing | pairing | transport | checkpoints
  | backup | recovery | releases | custody
deriving DecidableEq

def paths : List Path :=
  [.records,.directory,.sharing,.pairing,.transport,.checkpoints,
   .backup,.recovery,.releases,.custody]

structure Profile where
  suite : Nat
  provider : Nat
  verified : List Path
deriving DecidableEq

def ready (p : Profile) :=
  decide (0 < p.suite ∧ p.suite < 256) && paths.all (fun path => decide (path ∈ p.verified))

theorem coverage {p : Profile} (ok : ready p = true) (path : Path) : path ∈ p.verified := by
  simp only [ready,Bool.and_eq_true] at ok
  have all := List.all_eq_true.mp ok.2
  exact of_decide_eq_true (all path (by cases path <;> decide))

structure Config where
  profile : Profile
  generation : Nat
  retired : List Nat
deriving DecidableEq

def allows (c : Config) (o : Owner) : Bool :=
  o.pqOnly && ready c.profile && decide (c.profile.suite = o.suite ∧
    o.suite ∈ o.pqSuites ∧ o.suite ∉ c.retired ∧ c.generation ≤ Counters.limit)

-- The signed staging report covers the owner, predecessor, target and
-- complete verified copy. Substitution and generation replay are checked here.
structure Change where
  scope : Scope
  previous : Config
  target : Profile
  authenticated : Bool
  staged : Bool

def eligible (scope : Scope) (c : Config) (o : Owner) (r : Change) : Bool :=
  allows c o && r.authenticated && r.staged && ready r.target &&
    decide (r.scope = scope ∧ r.previous = c ∧ r.target.suite ∈ o.pqSuites ∧
      r.target.suite ∉ c.retired ∧ c.generation < Counters.limit ∧
      (r.target.suite ≠ o.suite ∨ r.target.provider ≠ c.profile.provider))

-- Same-suite replacements keep the current keys. Changing suites uses the
-- existing atomic key transition. Failure at either stage commits nothing.
def switch (scope : Scope) (c : Config) (o : Owner) (r : Change) : Option (Config × Owner) :=
  if eligible scope c o r then
    if r.target.suite = o.suite then
      some (⟨r.target,c.generation+1,c.retired⟩,o)
    else
      let result := migrate o r.target.suite o.pqSuites r.staged
      if result.2 then some (⟨r.target,c.generation+1,o.suite :: c.retired⟩,result.1)
      else none
  else none

variable {s : Scope} {a b : Config} {o next : Owner} {r : Change}

theorem accepted (h : switch s a o r = some (b,next)) :
    eligible s a o r = true ∧ b.profile = r.target ∧ b.generation = a.generation + 1 ∧
    a.retired ⊆ b.retired := by
  unfold switch at h
  split at h
  · rename_i ok
    split at h
    · simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨ok,rfl,rfl,List.Subset.refl _⟩
    · simp only at h
      split at h
      · simp at h
        obtain ⟨rfl,rfl⟩ := h
        exact ⟨ok,rfl,rfl,List.subset_cons_of_subset _ (List.Subset.refl _)⟩
      · contradiction
  · contradiction

theorem noFallback (h : switch s a o r = some (b,next)) (p : Path) :
    p ∈ b.profile.verified ∧ b.profile.suite ∈ o.pqSuites ∧
    b.profile.suite ∉ a.retired ∧ b.generation ≤ Counters.limit ∧
    r.previous = a ∧ r.scope = s ∧ r.authenticated = true ∧ r.staged = true := by
  obtain ⟨ok,eq,gen,_⟩ := accepted h
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq] at ok
  rw [eq,gen]
  exact ⟨coverage ok.1.2 p,ok.2.2.2.1,ok.2.2.2.2.1,ok.2.2.2.2.2.1,
    ok.2.2.1,ok.2.1,ok.1.1.1.2,ok.1.1.2⟩

theorem providerOnly (h : switch s a o r = some (b,next))
    (same : r.target.suite = o.suite) : next = o := by
  simp [switch,same] at h
  grind

theorem migration (h : switch s a o r = some (b,next)) (diff : r.target.suite ≠ o.suite) :
    o.suite ∈ b.retired ∧ next.suite = r.target.suite ∧
    next.workspace.locker.pending = [] ∧ next.journal = o.journal := by
  unfold switch at h
  split at h
  · dsimp only at h
    split at h
    · rename_i good
      have result := atomicSwitch o r.target.suite o.pqSuites r.staged good
      simp at h
      obtain ⟨rfl,rfl⟩ := h
      exact ⟨by simp,result.2.2.1,result.2.2.2.2.1,result.2.2.2.1⟩
    · contradiction
  · contradiction

-- Mandatory v1 entry point for managed operations. The lower-level owner
-- model is also used independently to exercise policy failure cases.
def dispatch (c : Config) (state : Conformance.State) (op : Conformance.Command) :=
  if allows c state.vault.host.owner then Conformance.step state op else (state,.deny)

theorem incomplete (c : Config) (state : Conformance.State) (op : Conformance.Command)
    (path : Path) (gap : path ∉ c.profile.verified) :
    dispatch c state op = (state,.deny) := by
  have bad : ready c.profile ≠ true := fun ok => gap (coverage ok path)
  simp [dispatch,allows,bad]

theorem mandatory (c : Config) (state : Conformance.State) (op : Conformance.Command)
    (off : state.vault.host.owner.pqOnly = false) :
    dispatch c state op = (state,.deny) := by simp [dispatch,allows,off]

end Vaults.Agility
