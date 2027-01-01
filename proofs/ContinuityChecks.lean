import Vaults

-- Kernel-checked synthetic scenarios. No external provider or real key.
namespace ContinuityChecks
open Vaults Vaults.CloudVault Vaults.Maintenance Vaults.Continuity

def policy : Policy := ⟨[1,2],2,5,10⟩
def graph (root : Nat) : Manifest :=
  ⟨root,[root,4],fun x => if x = 4 then [] else [4]⟩
def store : Storage Nat := ⟨[1,2],fun _ d => some d,id⟩
def start : State :=
  ⟨⟨.company 1,9,⟨5,7⟩,10,2,6,.personal,11,12,[],[15,16],[14],policy,false,0⟩,
    graph 7,policy,10,10,false⟩
def request (a : Anchor) (act : Action) (pointer digest : Nat) : Plan :=
  ⟨a,act,pointer,policy,digest,30⟩
def code : Evidence :=
  { plan := request start.anchor (.recover 17 21 22) 10 8
    codeKey := some 12, replacementConfirmed := true, terminal := true }
def candidate (e : Evidence) : Candidate Nat :=
  ⟨e,graph e.plan.digest,store,12,store,[e.plan.expected.head.digest,4]⟩
def applyPlan (s : State) (e : Evidence) (cut : Boundary := .acknowledged) :=
  publish s (some s.anchor) (candidate e) cut
def recovered := applyPlan start code
def unchanged (s : State) (e : Evidence) :=
  (applyPlan s e).anchor.epoch == s.anchor.epoch

-- Replacement can actually write after loss, including a lost confirmation.
def edit (s : State) (signer : Nat) :=
  (write s (some s.anchor) ⟨s.anchor,signer,41,true⟩ ⟨41,[41]⟩ 13 store).isSome
example : edit recovered 17 = true := by decide +kernel
example : edit recovered 15 = false := by decide +kernel
example : edit (applyPlan start code .lost) 17 = true := by decide +kernel
example : (applyPlan start code .before).anchor = start.anchor := by decide +kernel
example : unchanged recovered code := by decide +kernel
example : unchanged start {code with replacementConfirmed := false} := by decide +kernel
example : unchanged start {code with plan.action := .recover 14 21 22} := by decide +kernel
example : unchanged start {code with plan.action := .recover 17 21 12} := by decide +kernel
example : unchanged start {code with plan.expires := 12} := by decide +kernel
example : unchanged recovered {code with plan := request recovered.anchor (.recover 18 31 32) 10 9} :=
  by decide +kernel
def rotate : Evidence := {code with owner := true, codeKey := none, initiator := some 16, cosigner := some 15, plan.action := .rotate 16 21 22 [16]}
example : edit (applyPlan start rotate) 16 = true := by decide +kernel
example : unchanged start {rotate with replacementConfirmed := false} := by decide +kernel
example : edit (applyPlan start rotate) 15 = false := by decide +kernel

-- The owner can require an independent factor or a set of distinct voters.
def dual := {start with anchor.profile := .dual}
def pair := {code with plan.expected := dual.anchor}
example : unchanged dual pair := by decide +kernel
example : edit (applyPlan dual {pair with independent := true}) 17 = true := by decide +kernel
def company := {start with anchor.profile := .trustees [1,2,3] 2}
def votes := {code with plan.expected := company.anchor, codeKey := none, checkedDealing := some 12, votes := [1,2]}
example : edit (applyPlan company votes) 17 = true := by decide +kernel
example : unchanged company {votes with votes := [1,1,4]} := by decide +kernel
example : unchanged company {votes with checkedDealing := some 11} := by decide +kernel

-- Concurrent destinations, missing anchor, unknown outcome, conflict and
-- simultaneous loss of all devices and the original pointer service.
def moveTo (p : Nat) : Evidence :=
  {plan := request start.anchor .move p 7, owner := true, terminal := true}
def movedState := applyPlan start (moveTo 20)
example : movedState.anchor.pointer = 20 := by decide +kernel
example : unchanged movedState (moveTo 30) := by decide +kernel
example : (publish start (some movedState.anchor) (candidate (moveTo 30)) .acknowledged).anchor =
    start.anchor := by decide +kernel
example : unchanged start {moveTo 20 with terminal := false} := by decide +kernel
example : edit (conflict start) 15 = false := by decide +kernel
example : unchanged (conflict start) {moveTo 20 with plan.expected := (conflict start).anchor} :=
  by decide +kernel
def restore := {code with plan.destination := 20, terminal := false, emergency := true}
example : unchanged start restore := by decide +kernel
def emergency := {restore with relocationApproved := true}
example : edit (applyPlan start emergency) 17 = true := by decide +kernel
example : (publish start none (candidate emergency) .lost).anchor = start.anchor := by decide +kernel

-- Old-item loss is invisible on the fast path. A scan detects it, a verified
-- repair restores it, and losing every copy prevents a successful repair.
def missing : Storage Nat := {store with read := fun i d => if i = 1 ∧ d = 4 then none else some d}
def lost : Storage Nat := {store with read := fun _ d => if d = 4 then none else some d}
-- A complete new graph cannot make up for incomplete old data. One good
-- old copy is enough, even if it came from a different store.
def retry (s : State) (e : Evidence) (source : Storage Nat) (checkedBoxes := [7,4]) :=
  (publish s (some s.anchor) {candidate e with source, checkedBoxes} .acknowledged).anchor
example : retry start code missing = recovered.anchor := by decide +kernel
example : retry start code lost = start.anchor := by decide +kernel
example : retry start {code with owner := true, lossApproved := true} lost = start.anchor :=
  by decide +kernel
example : retry start code store [7] = start.anchor := by decide +kernel
example : retry company votes lost = company.anchor := by decide +kernel
example : retry dual {pair with independent := true} lost = dual.anchor := by decide +kernel
example : retry start code {store with read := fun _ d => some (d + 1)} = start.anchor :=
  by decide +kernel
def delta : Delta := ⟨9,[9]⟩
def damaged := scan start.baseline 15 missing
example : (incremental start.baseline 12 missing delta).isSome = true := by decide +kernel
example : (publish start (some start.anchor) {candidate code with store := missing} .acknowledged).anchor =
    start.anchor := by decide +kernel
example : health start.baseline 15 = .due := by decide +kernel
example : health start.baseline 20 = .expired := by decide +kernel
example : (incremental start.baseline 20 store delta).isSome = false := by decide +kernel
example : (incremental start.baseline 9 store delta).isSome = false := by decide +kernel
example : (incremental start.baseline 11 {store with roster := [1,3]} delta).isSome = false :=
  by decide +kernel
example : damaged.degraded = true := by decide +kernel
example : (incremental damaged 16 store delta).isSome = false := by decide +kernel
example : (scan damaged 16 (rebuild damaged.graph missing)).degraded = false := by decide +kernel
example : (scan damaged 16 (rebuild damaged.graph lost)).degraded = true := by decide +kernel

def requestScope : Scope := ⟨3,5,7,11,2,.repeatable 1⟩
example : permits ⟨requestScope,20⟩ 12 requestScope = true := by decide
example : permits ⟨requestScope,20⟩ 12 {requestScope with barrier := recovered.anchor.epoch}
    = false := by decide +kernel
example : let sign := {requestScope with action := .releaseSigning}
    permits ⟨sign,20⟩ 12 sign = false := by decide
example : (scan damaged 13 store).degraded = true := by decide +kernel

-- Frozen state is still a write barrier. The resolution must certify the
-- exact head, even if the ordinary recovery signature is already valid.
def frozen := conflict start
def resolvedCode : Evidence :=
  { code with
    plan.expected := frozen.anchor
    resolution := some frozen.anchor.head
    emergency := true }
example : edit (applyPlan frozen resolvedCode) 17 := by decide +kernel
example : unchanged frozen {resolvedCode with emergency := false} := by decide +kernel
example : unchanged frozen {resolvedCode with resolution := none} := by decide +kernel
example : unchanged frozen {resolvedCode with resolution := some ⟨5,99⟩} := by decide +kernel
example : unchanged frozen {resolvedCode with codeKey := none} := by decide +kernel
example : unchanged frozen {resolvedCode with plan.destination := 31} := by decide +kernel
example : unchanged (applyPlan frozen resolvedCode) resolvedCode := by decide +kernel

-- An unlocked writer's owner flag alone cannot rotate or mint a cosigner.
example : unchanged start {rotate with cosigner := none} := by decide +kernel
example : unchanged start {rotate with cosigner := some 16} := by decide +kernel
example : unchanged start {rotate with cosigner := some 14} := by decide +kernel
example : unchanged start {rotate with initiator := some 15} := by decide +kernel
example : unchanged start {rotate with cosigner := none, codeKey := some 24} := by decide +kernel
example : edit (applyPlan start {rotate with cosigner := none, codeKey := some 12}) 16 :=
  by decide +kernel
def rotated := applyPlan start rotate
example : unchanged rotated {code with plan := request rotated.anchor (.recover 18 31 32) 10 9} :=
  by decide +kernel

def add : Evidence :=
  { plan := request recovered.anchor (.enroll 17 18) 10 9
    owner := true, initiator := some 17, membershipApproved := true, possession := true }
def paired := applyPlan recovered add
def dropDevice : Evidence :=
  { plan := request paired.anchor (.remove 17 18) 10 10
    owner := true, initiator := some 17, membershipApproved := true }
def single := applyPlan paired dropDevice
example : paired.anchor.writers = [18,17] := by decide +kernel
example : edit paired 18 := by decide +kernel
example : unchanged recovered {add with membershipApproved := false} := by decide +kernel
example : unchanged recovered {add with possession := false} := by decide +kernel
example : unchanged recovered {add with plan.action := .enroll 17 16} := by decide +kernel
example : unchanged recovered {add with plan.action := .enroll 17 17} := by decide +kernel
example : unchanged paired add := by decide +kernel
example : unchanged paired {dropDevice with membershipApproved := false} := by decide +kernel
example : edit single 18 = false := by decide +kernel
example : edit single 17 := by decide +kernel
example : unchanged single {add with plan := request single.anchor (.enroll 17 18) 10 11} :=
  by decide +kernel
example : unchanged single {dropDevice with plan := request single.anchor (.remove 17 17) 10 11} :=
  by decide +kernel

-- Storage migration is independent of pointer migration.
def target := {policy with roster := [3,4]}
def migrate : Evidence :=
  { plan := {request start.anchor .changeStorage 10 7 with storage := target}
    owner := true, relocationApproved := true }
def migration : Candidate Nat := {candidate migrate with store.roster := [3,4]}
def swapped := publish start (some start.anchor) migration .acknowledged
example : swapped.anchor.pointer = 10 ∧ swapped.anchor.storage = target ∧
    swapped.anchor.head = start.anchor.head ∧ swapped.anchor.epoch = 3 := by decide +kernel
example : unchanged start migrate := by decide +kernel
-- The owner flag alone cannot redirect data, and fewer copies need consent.
def onwards (e : Evidence) : Anchor :=
  (publish start (some start.anchor) {candidate e with store.roster := e.plan.storage.roster}
    .acknowledged).anchor
def thin := {migrate with plan.storage := {target with copiesNeeded := 1}}
example : onwards {migrate with relocationApproved := false} = start.anchor := by decide +kernel
example : onwards thin = start.anchor := by decide +kernel
example : (onwards {thin with fewerCopies := true}).storage.copiesNeeded = 1 := by decide +kernel
example : onwards {code with plan.storage := thin.plan.storage, relocationApproved := true} =
    start.anchor := by decide +kernel
example : (publish start (some start.anchor) {migration with evidence.plan.destination := 20}
    .acknowledged).anchor = start.anchor := by decide +kernel
example : (publish start (some start.anchor) {migration with store.read := fun i d => if i = 3 ∧ d = 4 then none else some d} .acknowledged).anchor = start.anchor := by decide +kernel
example : (publish start (some start.anchor)
    {migration with evidence := {moveTo 20 with plan.storage := target}} .acknowledged).anchor =
    start.anchor := by decide +kernel

-- A superseded root is removable, while a linked item and pins survive.
def extended : State := {start with baseline.graph.inventory := [7,4,3]}
def cleanedState : State :=
  (cleanup extended (some extended.anchor) [] [3]).getD extended
def swept := erase store [3]
example : (scan extended.baseline 15 swept).degraded := by decide +kernel
example : cleanedState.baseline.graph.inventory = [7,4] := by decide +kernel
example : (scan cleanedState.baseline 15 swept).degraded = false := by decide +kernel
example : (write cleanedState (some cleanedState.anchor) ⟨cleanedState.anchor,15,9,true⟩
    delta 13 swept).isSome := by decide +kernel
example : (cleanup extended (some extended.anchor) [3] [3]).isSome = false := by decide +kernel
example : (cleanup extended (some extended.anchor) [] [4]).isSome = false := by decide +kernel
example : (cleanup extended (some extended.anchor) [] [7]).isSome = false := by decide +kernel
example : (cleanup extended (some cleanedState.anchor) [] [3]).isSome = false := by decide +kernel
example : (cleanup extended none [] [3]).isSome = false := by decide +kernel

-- Item 4 has no copy left. Item 6 is healthy. Book 7 linked to both.
def shelf : Manifest :=
  ⟨7,[7,4,6],fun x => if x = 7 then [4,6] else if x = 9 then [6] else []⟩
def hurt : State := {start with baseline := scan {start.baseline with graph := shelf} 11 lost}
def accept : Evidence :=
  { plan := request hurt.anchor (.acceptLoss [4] [7]) 10 9
    owner := true, initiator := some 15, lossApproved := true }
def smaller : Manifest := ⟨9,[9,6],shelf.children⟩
def settle (e : Evidence) (g : Manifest := smaller) (data : Storage Nat := lost) :=
  publish hurt (some hurt.anchor) ⟨e,g,data,12,data,[]⟩ .acknowledged
def settled := settle accept
def refused (s : State) := s.anchor.epoch == hurt.anchor.epoch
example : hurt.baseline.degraded := by decide +kernel
example : (write hurt (some hurt.anchor) ⟨hurt.anchor,15,9,true⟩ ⟨9,[9]⟩ 13 lost).isSome = false :=
  by decide +kernel
example : (write settled (some settled.anchor) ⟨settled.anchor,15,41,true⟩ ⟨41,[41]⟩ 13 lost).isSome :=
  by decide +kernel
example : settled.anchor.writers = [15,16] ∧ settled.baseline.graph.inventory = [9,6] := by
  decide +kernel
example : refused (settle {accept with lossApproved := false}) := by decide +kernel
example : refused (settle {accept with owner := false}) := by decide +kernel
example : refused (settle {accept with initiator := some 14}) := by decide +kernel
-- One surviving copy means repair, not loss.
example : refused (settle accept smaller missing) := by decide +kernel
-- A healthy item cannot vanish, unnamed or labelled as replaced or lost.
def emptied : Manifest := ⟨9,[9],fun _ => []⟩
example : refused (settle accept emptied) := by decide +kernel
example : refused (settle {accept with plan.action := .acceptLoss [4] [7,6]} emptied) := by
  decide +kernel
example : refused (settle {accept with plan.action := .acceptLoss [4,6] [7]} emptied) := by
  decide +kernel
example : refused (settle {accept with plan.action := .acceptLoss [] [7]}) := by decide +kernel

-- Adding recovery later. Each refusal is an attack that must fail.
def plain := {start with anchor.profile := .off}
def adding : Evidence :=
  { plan := request plain.anchor (.setRecovery 15 .personal 32) 10 7, owner := true
    initiator := some 15, independent := true, separate := true, possession := true
    replacementConfirmed := true }
example : unchanged plain adding = false := by decide +kernel
example : (applyPlan plain adding).anchor.profile = .personal := by decide +kernel
example : unchanged plain {adding with owner := false} := by decide +kernel                 -- stolen device
example : unchanged plain {adding with independent := false} := by decide +kernel           -- device and owner key
example : unchanged plain {adding with separate := false} := by decide +kernel              -- one key in both roles
example : unchanged plain {adding with initiator := none} := by decide +kernel              -- both keys, no device
example : unchanged plain {adding with possession := false} := by decide +kernel            -- key nobody holds
example : unchanged plain {adding with replacementConfirmed := false} := by decide +kernel  -- unchecked backup
example : unchanged plain {adding with plan.action := .setRecovery 14 .personal 32, initiator := some 14} := by
  decide +kernel                                                                            -- removed device
example : unchanged plain {adding with plan.action := .setRecovery 15 .personal 12} := by decide +kernel
example : unchanged plain {adding with plan.action := .setRecovery 15 (.trustees [1,1] 2) 32} := by decide +kernel
example : unchanged (conflict plain) {adding with plan.expected := (conflict plain).anchor} := by decide +kernel
-- Three trusted people can be named, never fewer than two needed.
def naming := {adding with plan.action := .setRecovery 15 (.trustees [1,2,3] 2) 32}
example : (applyPlan plain naming).anchor.profile = .trustees [1,2,3] 2 := by decide +kernel
example : unchanged plain {naming with plan.action := .setRecovery 15 (.trustees [1,2,3] 1) 32} := by decide +kernel
example : unchanged plain {naming with possession := false} := by decide +kernel            -- someone hasn't accepted
-- Two of them recover the vault. One alone, or one twice, does not.
def named := applyPlan plain naming
def byTwo := {code with plan := request named.anchor (.recover 17 21 22) 10 8, codeKey := none, votes := [1,3], checkedDealing := some 32}
example : edit (applyPlan named byTwo) 17 = true := by decide +kernel
example : unchanged named {byTwo with votes := [1]} := by decide +kernel
example : unchanged named {byTwo with votes := [1,1]} := by decide +kernel
example : unchanged named {byTwo with votes := [1,9]} := by decide +kernel                   -- stranger
example : unchanged named {byTwo with checkedDealing := some 12} := by decide +kernel        -- older dealing
-- A second live device can stand in for the separate key. The same one cannot.
def byPeer := {adding with independent := false, separate := false, cosigner := some 16}
example : unchanged plain byPeer = false := by decide +kernel
example : unchanged plain {byPeer with cosigner := some 15} := by decide +kernel
example : unchanged plain {byPeer with cosigner := some 14} := by decide +kernel
-- The new code then recovers the vault. The plan cannot be used twice.
def ready := applyPlan plain adding
def firstUse := {code with plan := request ready.anchor (.recover 17 21 22) 10 8, codeKey := some 32}
example : edit (applyPlan ready firstUse) 17 = true := by decide +kernel
example : unchanged ready adding := by decide +kernel
-- Existing recovery. Owner, separate key and a device are not enough.
def swapping := {adding with plan := request start.anchor (.setRecovery 15 .dual 32) 10 7}
example : unchanged start swapping := by decide +kernel
example : unchanged start {swapping with codeKey := some 12} = false := by decide +kernel
example : unchanged start {swapping with codeKey := some 12, owner := false} := by decide +kernel
-- Leaving the dual profile needs both of its factors.
def weaker := {adding with plan := request dual.anchor (.setRecovery 15 .personal 32) 10 7, codeKey := some 12}
example : unchanged dual {weaker with independent := false} := by decide +kernel
example : unchanged dual weaker = false := by decide +kernel
def disabling := {swapping with plan := request start.anchor (.setRecovery 15 .off 32) 10 7, possession := false}
example : unchanged start disabling := by decide +kernel
example : (applyPlan start {disabling with codeKey := some 12}).anchor.profile = .off := by decide +kernel

-- Changing the root without losing the other devices.
def keeping (keep : List Nat) : Evidence := {rotate with plan.action := .rotate 16 21 22 keep}
example : edit (applyPlan start (keeping [15,16])) 15 = true := by decide +kernel
example : edit (applyPlan start (keeping [15,16])) 16 = true := by decide +kernel
example : 15 ∈ (applyPlan start (keeping [16])).anchor.blocked := by decide +kernel
example : unchanged start (keeping [15]) := by decide +kernel        -- leaves out the changing device
example : unchanged start (keeping [14,16]) := by decide +kernel     -- brings back a removed device
example : unchanged start (keeping [16,99]) := by decide +kernel     -- slips in an unknown device
example : unchanged start (keeping [16,16]) := by decide +kernel
example : unchanged start {keeping [15,16] with owner := false} := by decide +kernel
example : unchanged start {keeping [15,16] with cosigner := none} := by decide +kernel

-- Replacing a lost approval key.
def newKey (ownerKey : Bool) : Evidence :=
  { plan := request start.anchor (.replaceApprover 15 ownerKey) 10 7, owner := true
    initiator := some 15, otherApprover := true, possession := true }
def lostOwner := {newKey true with owner := false, codeKey := some 12}
example : unchanged start (newKey false) = false := by decide +kernel
example : unchanged start {newKey false with otherApprover := false, codeKey := some 12} = false := by decide +kernel
example : unchanged start lostOwner = false := by decide +kernel
example : unchanged start {newKey false with otherApprover := false} := by decide +kernel  -- owner key alone
example : unchanged start {newKey false with owner := false} := by decide +kernel
example : unchanged start {newKey false with possession := false} := by decide +kernel     -- key nobody holds
example : unchanged start {newKey false with initiator := none} := by decide +kernel       -- no device
example : unchanged start {newKey false with plan.action := .replaceApprover 14 false, initiator := some 14} := by
  decide +kernel                                                                           -- removed device
example : unchanged start {lostOwner with codeKey := none} := by decide +kernel            -- no recovery key
example : unchanged start {lostOwner with otherApprover := false} := by decide +kernel     -- recovery key alone
example : unchanged (conflict start) {newKey false with plan.expected := (conflict start).anchor} := by decide +kernel
example : unchanged (applyPlan start (newKey false)) (newKey false) := by decide +kernel   -- used twice

end ContinuityChecks
