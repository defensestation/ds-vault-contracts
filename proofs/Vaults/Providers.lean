import Vaults.Workspaces

namespace Vaults.Providers
open Runtime Workspaces

-- Inputs are observations verified by the owner host, not self-assertions
-- by plugins. Selecting a repository does not select a trust root.
inductive StorageMode where
  | snapshot
  | concurrentSync
  | privateRounds
deriving DecidableEq

structure Storage where
  opaqueIO : Bool
  conditionalWrite : Bool
  scheduledPublish : Bool
  sharedDistribution : Bool
  directUserRoute : Bool

def supports (backend : Storage) (mode : StorageMode) : Bool :=
  backend.opaqueIO &&
    match mode with
    | .snapshot => true
    | .concurrentSync => backend.conditionalWrite
    | .privateRounds => backend.scheduledPublish && backend.sharedDistribution &&
                       !backend.directUserRoute

theorem directIsIneligible (b : Storage) (h : b.directUserRoute = true) :
    supports b .privateRounds = false := by
  simp [supports, h]

theorem syncNeedsConflictCheck (b : Storage) (h : supports b .concurrentSync = true) :
    b.conditionalWrite = true := by
  simp [supports] at h
  exact h.2

-- An owner selects the authenticated suite and minimum key protection.
structure Requirements where
  suite : Id
  hardware : Bool
  nonexportable : Bool
  authn : Id
  authz : Option Id

structure Crypto where
  suite : Id
  hardware : Bool
  nonexportable : Bool
  handles : ClientOp → Bool

def compatible (cfg : Requirements) (crypto : Crypto) (op : ClientOp) : Bool :=
  crypto.suite == cfg.suite && (!cfg.hardware || crypto.hardware) &&
    (!cfg.nonexportable || crypto.nonexportable) && crypto.handles op

-- Provider IDs refer to the owner's allowlist. A built-in device credential
-- also has an ID. No external provider is necessary for the built-in mode.
structure Identity where
  provider : Id
  session : Session

structure Decision where
  provider : Id
  issuer : Domain
  subject : Id
  operation : ClientOp
  allowed : Bool
  fresh : Bool

def restrict (cfg : Requirements) (s : Session) (q : ScopedOp)
    (evidence : Option Decision) : Bool :=
  match cfg.authz, evidence with
  | none, none => true
  | some id, some d => d.provider == id && decide (d.issuer = q.domain) &&
    d.subject == s.subject && decide (d.operation = q.op) && d.allowed && d.fresh
  | _, _ => false

-- The host selects requirements for the target domain and verifies freshness
-- for this exact request. No online storage call is needed for a local read.
def invoke (p : Portfolio) (requirements : Domain → Requirements) (crypto : Crypto)
    (identity : Option Identity) (decision : Option Decision) (q : ScopedOp) :
    Portfolio × Boundary.Result :=
  let cfg := requirements q.domain
  match identity with
  | none => (p, .deny)
  | some i =>
    if i.provider == cfg.authn && compatible cfg crypto q.op &&
        restrict cfg i.session q decision then
      Workspaces.execute p i.session q
    else (p, .deny)

variable (p : Portfolio) (cfg : Domain → Requirements) (crypto : Crypto)
  (i : Identity) (d : Option Decision) (q : ScopedOp)

theorem cannotExpand (blocked : Workspaces.execute p i.session q = (p, .deny)) :
    invoke p cfg crypto (some i) d q = (p, .deny) := by
  simp [invoke, blocked]

theorem absentAuthentication :
    invoke p cfg crypto none d q = (p, .deny) := by rfl

theorem requiredPolicyMissing (id : Id) (h : (cfg q.domain).authz = some id) :
    invoke p cfg crypto (some i) none q = (p, .deny) := by
  simp [invoke, restrict, h]

theorem noHardwareFallback (req : (cfg q.domain).hardware = true)
    (soft : crypto.hardware = false) :
    invoke p cfg crypto (some i) d q = (p, .deny) := by
  simp [invoke, compatible, req, soft]

theorem noSuiteSubstitution (h : crypto.suite ≠ (cfg q.domain).suite) :
    invoke p cfg crypto (some i) d q = (p, .deny) := by
  simp [invoke, compatible, h]

theorem wrongIdentityProvider (h : i.provider ≠ (cfg q.domain).authn) :
    invoke p cfg crypto (some i) d q = (p, .deny) := by
  simp [invoke, h]

theorem wrongDecision (e : Decision) (h : e.operation ≠ q.op) :
    invoke p cfg crypto (some i) (some e) q = (p, .deny) := by
  cases selected : (cfg q.domain).authz <;> simp [invoke, restrict, selected, h]

end Vaults.Providers
