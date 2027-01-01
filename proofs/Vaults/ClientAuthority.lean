import Vaults.ProviderContracts

namespace Vaults.ClientAuthority
open ProviderContracts

inductive Phase where
  | absent | proposed | approved | active (generation : Nat) | suspended | retired
deriving DecidableEq

structure Registry where
  scope : Scope
  serial : Nat := 1
  phase : App → Phase := fun _ => .absent
  blockedDevices : List Nat := []

def live (r : Registry) (a : App) : Option Nat :=
  if a.device ∈ r.blockedDevices then none else
    match r.phase a with
    | .active g => some g
    | _ => none

def setPhase (f : App → Phase) (a : App) (p : Phase) :=
  fun b => if b = a then p else f b

def transition (r : Registry) : Change → Option (App → Phase)
  | .propose a =>
    if r.phase a = .absent ∧ a.device ∉ r.blockedDevices then
      some (setPhase r.phase a .proposed) else none
  | .approve a =>
    if r.phase a = .proposed ∨ r.phase a = .suspended then
      some (setPhase r.phase a .approved) else none
  | .activate a =>
    if r.phase a = .approved ∧ a.device ∉ r.blockedDevices then
      some (setPhase r.phase a (.active r.serial)) else none
  | .suspend a =>
    if (live r a).isSome then some (setPhase r.phase a .suspended) else none
  | .revoke a => some (setPhase r.phase a .retired)
  | .replace a b =>
    if a ≠ b ∧ (live r a).isSome = true ∧ r.phase b = .proposed ∧
        b.device ∉ r.blockedDevices then
      some (setPhase (setPhase r.phase a .retired) b .approved)
    else none

def applyChange (r : Registry) (action : Change) (e : Evidence) : Option Registry :=
  if authorized ⟨r.scope,r.serial,action⟩ e ∧ r.serial < Counters.limit then
    (transition r action).map fun f => {r with serial := r.serial+1, phase := f}
  else none

variable {r t : Registry} {action : Change} {e : Evidence}

theorem guardChange (ok : applyChange r action e = some t) :
    authorized ⟨r.scope,r.serial,action⟩ e ∧ t.serial = r.serial+1 ∧
    t.scope = r.scope ∧ t.blockedDevices = r.blockedDevices ∧
    transition r action = some t.phase := by
  unfold applyChange at ok
  split at ok
  · rename_i h
    obtain ⟨f,hf,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact ⟨h.1,rfl,rfl,rfl,hf⟩
  · contradiction

theorem noReplay (ok : applyChange r action e = some t) (other : Change) :
    applyChange t other e = none := by
  obtain ⟨h,serial,_⟩ := guardChange ok
  have stale : e.signed.serial ≠ t.serial := by simp [h.1,serial]
  have no : ¬ authorized ⟨t.scope,t.serial,other⟩ e :=
    fun a => stale (exactScope a).2.1
  simp [applyChange,no]

theorem retiredStays (ok : applyChange r action e = some t) (app : App)
    (gone : r.phase app = .retired) : t.phase app = .retired := by
  have step := (guardChange ok).2.2.2.2
  cases action <;> simp only [transition] at step
  all_goals
    try split at step <;> try contradiction
    have same := congrFun (Option.some.inj step).symm app
    simp only [setPhase] at same
    have dead : live r app = none := by simp [live,gone]
    grind

theorem blockedStays (ok : applyChange r action e = some t) (app : App)
    (bad : app.device ∈ r.blockedDevices) : live t app = none := by
  simp [live,(guardChange ok).2.2.2.1,bad]

theorem otherOwner (bad : e.signed.scope ≠ r.scope) :
    applyChange r action e = none := by
  have no : ¬ authorized ⟨r.scope,r.serial,action⟩ e :=
    fun h => bad (exactScope h).1
  simp [applyChange,no]

end Vaults.ClientAuthority
