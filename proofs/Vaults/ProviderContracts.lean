import Vaults.Protocol

namespace Vaults.ProviderContracts
open Workspaces Runtime Providers

-- A host verifies the complete decision against the current owner pins.
-- Neither the requester nor a storage adapter can construct trusted evidence.
structure Scope where
  domain : Domain
  vault : Id
deriving DecidableEq

structure App where
  installation : Id
  device : Id
  measurement : Id
deriving DecidableEq

inductive Change where
  | propose (app : App)
  | approve (app : App)
  | activate (app : App)
  | suspend (app : App)
  | revoke (app : App)
  | replace (old next : App)
deriving DecidableEq

structure Statement where
  scope : Scope
  serial : Nat
  action : Change
deriving DecidableEq

structure Evidence where
  signed : Statement
  ownerVerified : Bool
  independentReview : Bool

def authorized (s : Statement) (e : Evidence) : Prop :=
  e.signed = s ∧ e.ownerVerified = true ∧ e.independentReview = true

instance (s : Statement) (e : Evidence) : Decidable (authorized s e) := by
  unfold authorized
  infer_instance

-- Private recovery additionally needs conditional publication and a retained
-- witness. These facts are verified outside the transition system.
structure Backend where
  capabilities : Storage
  independentWitness : Bool

def suitable (b : Backend) : Bool :=
  supports b.capabilities .privateRounds &&
  supports b.capabilities .concurrentSync && b.independentWitness

theorem exactScope {s : Statement} {e : Evidence} (ok : authorized s e) :
    e.signed.scope = s.scope ∧ e.signed.serial = s.serial ∧ e.signed.action = s.action := by
  simp [ok.1]

theorem privateRequires (b : Backend) (ok : suitable b = true) :
    b.capabilities.directUserRoute = false ∧ b.capabilities.conditionalWrite = true ∧
    b.independentWitness = true := by
  simp [suitable,supports] at ok
  grind

theorem ownerRequired (s : Statement) (e : Evidence) (bad : e.ownerVerified = false) :
    ¬ authorized s e := by simp [authorized,bad]

end Vaults.ProviderContracts
