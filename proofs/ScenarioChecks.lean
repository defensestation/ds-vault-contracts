import Vaults

-- Small, executable examples of existing model behavior. The identifiers
-- and times are synthetic. These checks do not exercise product code.
namespace ScenarioChecks

section
open Vaults.LockerIdentity
example : allocate [4] [[0,4,5],[5,6]] = some [5,6] := by decide +kernel
example : allocate [4] [[5],[0,4,5]] = none := by decide +kernel
end

section
open Vaults.Collections
def root : Folder := ⟨1, none, 100, []⟩
def child : Folder := ⟨2, some 1, 100, []⟩
-- Equal labels are harmless. Equal IDs, missing parents and cycles fail.
example : valid [root, child] = true := by decide +kernel
example : valid [root, {child with id := 1, parent := none}] = false := by decide +kernel
example : valid [child] = false := by decide +kernel
example : valid [{root with parent := some 2}, child] = false := by decide +kernel
end

section
open Vaults.Trustees
def waiting : Case := ⟨50, 10, true, false⟩
example : mayRelease waiting 59 = false := by decide +kernel
example : mayRelease waiting 60 = true := by decide +kernel
example : mayRelease {waiting with recognised := false} 61 = false := by decide +kernel
example : mayRelease {waiting with objected := true} 61 = false := by decide +kernel
end

section
open Vaults.Approvers
def roleKeys : Registry := ⟨[(1,10),(2,20),(3,20)], 40, [5]⟩
-- Losing one assignment keeps the key live. Losing both retires it once.
example : (RolePlan.result ⟨[(1,10),(2,30),(3,20)],[10,20],[30],false⟩ roleKeys).retired = [5] :=
  by decide +kernel
example : (RolePlan.result ⟨[(1,10),(2,30),(3,30)],[10,20],[30],false⟩ roleKeys).retired = [5,20] :=
  by decide +kernel
end

section
open Vaults.Passkey
def bank : Full := ⟨⟨⟨["example","bank"],7,8,9,10⟩, ("sam","Sam")⟩,some 3,none,true⟩
def terms : Terms := ⟨"shop", 1200, "CAD", "card"⟩
def pay : Payment := ⟨bank.item.key.site, ⟨true,["example","shop"]⟩, 42, terms, terms, true, true⟩
example : confirm bank pay = some (.payment pay.site pay.shop 42 terms 7) := by decide +kernel
example : confirm bank {pay with shown.amount := 1201} = none := by decide +kernel
example : confirm bank {pay with verified := false} = none := by decide +kernel
example : confirm {bank with pays := false} pay = none := by decide +kernel
end

section
open Vaults.Release
def releasePolicy : Policy := ⟨1,1,1,⟨1,10,1,1,90⟩,5,11,none⟩
def candidate : Manifest := ⟨1,20,2,1,100⟩
def publisherOnly : Evidence := ⟨20,11,0,true,false⟩
def reviewedPolicy := {releasePolicy with requiredReviewer := some 22}
def withReview := {publisherOnly with reviewer := 22, reviewed := true}
example : eligible releasePolicy candidate publisherOnly := by decide +kernel
example : ¬ eligible releasePolicy candidate {withReview with published := false} := by decide +kernel
example : ¬ eligible releasePolicy candidate {withReview with publisher := 10} := by decide +kernel
example : eligible reviewedPolicy candidate withReview := by decide +kernel
example : ¬ eligible reviewedPolicy candidate {withReview with reviewer := 23} := by decide +kernel
example : ¬ eligible {releasePolicy with requiredReviewer := some 11} candidate
    {withReview with reviewer := 11} := by decide +kernel
-- A reviewer required during the probe must be present before activation.
example : (promote releasePolicy reviewedPolicy candidate publisherOnly publisherOnly true).2 =
    false := by decide +kernel

def movePlan : Migration := ⟨⟨1,10,1⟩, ⟨1,11,2⟩, 80⟩
def attempt := commitMigration movePlan.source movePlan
example : attempt none true true true = (movePlan.source,false) := by decide +kernel
example : attempt (some {movePlan with releaseDigest := 81}) true true true =
    (movePlan.source,false) := by decide +kernel
example : commitMigration ⟨1,12,1⟩ movePlan (some movePlan) true true true =
    (⟨1,12,1⟩,false) := by decide +kernel
example : attempt (some movePlan) false true true = (movePlan.source,false) := by decide +kernel
example : attempt (some movePlan) true false true = (movePlan.source,false) := by decide +kernel
example : attempt (some movePlan) true true false = (movePlan.source,false) := by decide +kernel
example : attempt (some movePlan) true true true = (movePlan.target,true) := by decide +kernel
end

section
open Vaults.Workspaces
example : serviceFresh (some 59) false true = true := by decide +kernel
example : serviceFresh (some 60) false true = false := by decide +kernel
example (age : Option Nat) (standing : Bool) : serviceFresh age true standing = false := by
  cases age <;> simp [serviceFresh]
example (age : Option Nat) (grace : Nat) : serviceFresh age true false grace = false := by
  cases age <;> simp [serviceFresh]
example : serviceFresh none true true 900 = false := by decide +kernel
example : serviceFresh (some 119) true true 120 = true := by decide +kernel
example : serviceFresh (some 120) true true 120 = false := by decide +kernel
example : serviceFresh (some 899) true true 900 = true := by decide +kernel
example : serviceFresh (some 900) true true 900 = false := by decide +kernel
example : serviceFresh (some 61) true true 901 = false := by decide +kernel
end

end ScenarioChecks

namespace RuntimeChecks
open Vaults.RuntimeProtection
def host : Target := ⟨true, true, true, true⟩
def caller : Target := ⟨false, false, true, false⟩
def cold : Session := ⟨false, 0, []⟩
example : accepts caller ⟨.outside, .pass, .pass, .unavailable, .pass, .unavailable⟩ = true := by decide +kernel
example : accepts host { expected host with hardware := .unavailable } = false := by decide +kernel
example : accepts caller { expected caller with constantTime := .unknown } = false := by decide +kernel
def reopened := [Event.start (expected host), .borrow, .borrow, .close, .start (expected host),
  .borrow, .finish 0 true].foldl (step host) cold
example : reopened.live = [2] ∧ canReturn reopened 2 true = true ∧
    canReturn reopened 1 true = false := by decide +kernel
end RuntimeChecks
