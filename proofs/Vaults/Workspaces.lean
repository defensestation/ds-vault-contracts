import Vaults.Client

namespace Vaults.Workspaces
open Runtime

-- Distinct pinned roots even when the employee and device are the same.
inductive Domain where
  | personal (root : Id)
  | company (root : Id)
deriving DecidableEq

-- Extra service-host check before permission evaluation. Age in seconds is
-- measured from a verified register read. Missing or invalid evidence gives none.
-- Personal offline reading and drafts do not pass through this check.
def serviceFresh (age : Option Nat) (unreachable standing : Bool)
    (ownerGrace : Nat := 0) : Bool :=
  match age with
  | none => false
  | some elapsed =>
    if unreachable then standing && decide (elapsed < ownerGrace ∧ ownerGrace ≤ 900)
    else decide (elapsed < 60)

-- Each domain independently chooses its members, device requirements and
-- operation policy. Only the trusted host supplies authenticated evidence.
structure Workspace where
  locker : Locker
  release : Release.Policy
  enrolled : Id → Bool
  deviceOK : Id → Bool
  permits : Id → ClientOp → Bool
  onlineOnly : Bool

abbrev Portfolio := Domain → Workspace

structure Session where
  issuer : Domain
  subject : Id
  freshAuthority : Bool

structure ScopedOp where
  domain : Domain
  op : ClientOp

def accepts (w : Workspace) (s : Session) (q : ScopedOp) : Bool :=
  decide (s.issuer = q.domain) && w.enrolled s.subject && w.deviceOK s.subject &&
    !(w.locker.revoked.contains s.subject) && w.permits s.subject q.op &&
    (!w.onlineOnly || s.freshAuthority)

def put (p : Portfolio) (d : Domain) (w : Workspace) : Portfolio :=
  fun other => if other = d then w else p other

def execute (p : Portfolio) (s : Session) (q : ScopedOp) : Portfolio × Boundary.Result :=
  let w := p q.domain
  if accepts w s q then
    let (updated, result) := dispatch w.release w.locker s.subject q.op
    (put p q.domain {w with locker := updated}, result)
  else (p, .deny)

-- Privileged owner transition. Valid authorization by this domain is a precondition.
def offboard (p : Portfolio) (company employee : Id) : Portfolio :=
  let d := Domain.company company
  let w := p d
  put p d {w with locker := change w.locker (.revoke employee)}

theorem wrongIssuer (p : Portfolio) (s : Session) (q : ScopedOp)
    (h : s.issuer ≠ q.domain) : execute p s q = (p, .deny) := by
  simp [execute, accepts, h]

theorem localEffect (p : Portfolio) (s : Session) (q : ScopedOp)
    (other : Domain) (h : other ≠ q.domain) : (execute p s q).1 other = p other := by
  unfold execute
  dsimp only
  split <;> simp [put, h]

theorem independentExit (p : Portfolio) (company employee : Id) (other : Domain)
    (h : other ≠ .company company) : offboard p company employee other = p other := by
  simp [offboard, put, h]

theorem personalSurvives (p : Portfolio) (company employee personal : Id) :
    offboard p company employee (.personal personal) = p (.personal personal) := by
  apply independentExit
  simp

theorem noOfflineUse (p : Portfolio) (s : Session) (q : ScopedOp)
    (required : (p q.domain).onlineOnly = true) (stale : s.freshAuthority = false) :
    execute p s q = (p, .deny) := by
  simp [execute, accepts, required, stale]

theorem exitDenies (p : Portfolio) (company employee : Id) (fresh : Bool) (op : ClientOp) :
    let d := Domain.company company
    let p' := offboard p company employee
    execute p' ⟨d, employee, fresh⟩ ⟨d, op⟩ = (p', .deny) := by
  have revoked : employee ∈ (offboard p company employee (.company company)).locker.revoked := by
    by_cases h : employee ∈ (p (.company company)).locker.revoked <;>
      simp [offboard, put, change, h]
  simp [execute, accepts, revoked]

end Vaults.Workspaces
