import Vaults

-- Synthetic scenarios for storage and registers that check nothing.
namespace BackendChecks
open Vaults Vaults.Maintenance Vaults.Continuity Vaults.Backend

def policy : Policy := ⟨[1,2],2,5,10⟩
def start : Record :=
  ⟨⟨.company 1,9,⟨5,7⟩,10,2,6,.personal,11,12,[],[15,16],[14],policy,false,0⟩, 90⟩
def saved (a : Record) (signer digest : Nat) (valid := true) : Change × Record :=
  (.save ⟨a.anchor,signer,digest,valid⟩,
    {a with anchor.head := ⟨a.anchor.head.sequence + 1,digest⟩})
def planned (a : Record) (e : Evidence) (next : Nat := 90) : Change × Record :=
  (.plan e next, ⟨advance a.anchor e.plan, approversAfter a e.plan next⟩)

def one := saved start 15 41
def two := saved one.2 16 42
def honest : Log := [two, one]
example : accept start [one] honest = honest := by decide +kernel

-- Rollback, a skipped entry and a junk tip leave the device where it was.
example : accept start honest [one] = honest := by decide +kernel
example : accept start honest [] = honest := by decide +kernel
example : accept start [] [two] = [] := by decide +kernel
example : accept start honest [saved two.2 14 43, two, one] = honest := by decide +kernel  -- removed device
example : accept start honest [saved two.2 99 43, two, one] = honest := by decide +kernel  -- unknown device
example : accept start honest [saved two.2 15 43 false, two, one] = honest := by decide +kernel  -- bad signature
example : accept start honest [(two.1, {two.2 with anchor.writers := [99]}), one] = honest := by decide +kernel

-- A register shows two devices different branches. Each accepts its own, and
-- no later history satisfies both.
def left : Log := [saved start 15 41]
def right' : Log := [saved start 16 51]
example : accept start [] left = left ∧ accept start [] right' = right' := by decide +kernel
example : accept start left right' = left ∧ accept start right' left = right' := by decide +kernel
example : accept start left (saved (last start right') 16 52 :: right') = left := by decide +kernel

-- Plans need their approvals even when the register checks none of them.
def moved : Evidence :=
  { plan := ⟨two.2.anchor,.changeStorage,10,⟨[1,3],2,5,10⟩,42,30⟩, owner := true, relocationApproved := true }
example : accept start honest (planned two.2 moved :: honest) ≠ honest := by decide +kernel
example : accept start honest (planned two.2 {moved with owner := false} :: honest) = honest := by decide +kernel
example : accept start honest (planned two.2 {moved with relocationApproved := false} :: honest) = honest := by
  decide +kernel
-- Any accepted change ends an approval that was not used yet.
def three := saved two.2 15 43
example : accept start (three :: honest) (planned three.2 moved :: three :: honest) = three :: honest := by
  decide +kernel

-- Approval keys change only by recovery or by replacing one lost key.
def recovering : Evidence :=
  { plan := ⟨two.2.anchor,.recover 17 21 22,10,policy,43,30⟩, codeKey := some 12, replacementConfirmed := true }
example : (planned two.2 recovering 91).2.approvers = 91 := by decide
example : accept start honest (planned two.2 recovering 91 :: honest) ≠ honest := by decide +kernel
example : accept start honest
    ((.plan moved 91, {(planned two.2 moved).2 with approvers := 91}) :: honest) = honest := by decide +kernel

def replacing : Evidence :=
  { plan := ⟨two.2.anchor,.replaceApprover 15 false,10,policy,42,30⟩, owner := true
    initiator := some 15, otherApprover := true, possession := true }
example : (last start (accept start honest (planned two.2 replacing 91 :: honest))).approvers = 91 := by decide +kernel
example : accept start honest (planned two.2 {replacing with otherApprover := false} 91 :: honest) = honest := by
  decide +kernel

-- A live writer may freeze. A frozen vault takes no ordinary save.
def frozen : Change × Record := (.freeze 15, {two.2 with anchor.frozen := true})
example : accept start honest (frozen :: honest) = frozen :: honest := by decide +kernel
example : accept start (frozen :: honest) (saved frozen.2 15 43 :: frozen :: honest) = frozen :: honest := by
  decide +kernel

-- A new device. One honest mirror exposes an old copy.
example : fresh start honest [honest, [one]] = some honest := by decide +kernel
example : fresh start [one] [honest] = none := by decide +kernel
example : fresh start left [right'] = none := by decide +kernel

-- Negative controls. These attacks succeed and the papers must say so.
example : fresh start [one] [] = some [one] := by decide +kernel          -- no mirror: old copy accepted
example : fresh start [one] [[one], []] = some [one] := by decide +kernel -- every mirror colludes
example : accept start honest (planned two.2 {moved with plan.expires := 0} :: honest) ≠ honest := by
  decide +kernel                                                          -- late use of an expired plan

-- Witness groups. Four members, three signatures: one liar is harmless and two are not.
def votes (liars : List Nat) (i tip : Nat) : Bool := i ∈ liars || (i < 3 && tip == 1) || (i == 3 && tip == 2)
example : [0,1,2,3].countP (votes [] · 1) = 3 ∧ [0,1,2,3].countP (votes [0] · 2) = 2 := by decide
example : [0,1,2,3].countP (votes [0,1] · 1) = 3 ∧ [0,1,2,3].countP (votes [0,1] · 2) = 3 := by decide
-- Two of three members suffice only while none of them lies.
example : [0,1,3].countP (votes [0] · 1) = 2 ∧ [0,1,3].countP (votes [0] · 2) = 2 := by decide

example : swap (swap ⟨4,1⟩ 4 2) 4 3 = ⟨5,2⟩ := by decide
end BackendChecks
