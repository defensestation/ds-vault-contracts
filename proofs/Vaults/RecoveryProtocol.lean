import Vaults.ClientReplacement
import Vaults.Placement

namespace Vaults.RecoveryProtocol
open ProviderContracts ClientAuthority ClientReplacement

-- One protected authority per vault. The existing journal's stable locker
-- number identifies this authority, never an external placement address.
structure Vault where
  host : Host
  index : Placement.Index
  trustees : List Nat
  threshold : Nat
  hardware : Bool

-- Trustees approve the replacement challenge, which names the lost device.
-- The owner authenticates that challenge, the current registry serial and the
-- exact private snapshot together. The independent anchor models the
-- authenticated snapshot by value, without a hash model.
structure Plan where
  serial : Nat
  challenge : Admission.Challenge
  snapshot : Placement.Index
deriving DecidableEq

-- The blocked device is read from the trustee-approved statement only.
def Plan.lost (p : Plan) : Nat := p.challenge.lost

structure Request where
  plan : Plan
  ownerVerified : Bool
  witness : Option (List Nat)
  report : Admission.Report
  votes : List Admission.Vote
  pools : List (List Nat)

def policy (s : Vault) (q : Request) : Admission.Policy :=
  let o := s.host.owner
  ⟨q.plan.challenge,s.trustees,s.threshold,o.workspace.release.now.toNat,q.witness,
    s.hardware,o.pqOnly,o.pqSuites,none⟩

def eligible (s : Vault) (q : Request) : Prop :=
  let r := s.host.clients
  q.ownerVerified = true ∧ r.scope = scope s.host.owner ∧
  q.plan.serial = r.serial ∧ r.serial < Counters.limit ∧
  q.plan.lost ≠ q.plan.challenge.device ∧
  q.plan.challenge.device ∉ r.blockedDevices ∧ q.plan.snapshot = s.index

instance (s : Vault) (q : Request) : Decidable (eligible s q) := by
  unfold eligible
  infer_instance

def reset (r : Registry) (lost : Nat) : Registry :=
  {r with
    serial := r.serial + 1
    blockedDevices := lost :: r.blockedDevices
    phase := fun a => if a.device = lost then .retired else
      match r.phase a with
      | .retired => .retired
      | .absent => .absent
      | _ => .suspended}

def recoverOwner (s : Vault) (q : Request) :=
  Lifecycle.recover s.host.owner (policy s q) q.report q.votes

def install (s : Vault) (q : Request) (i : Placement.Index) : Vault :=
  {s with
    index := i
    host := ⟨(recoverOwner s q).1, reset s.host.clients q.plan.lost, fun _ => none⟩}

-- All subdecisions are pure. Publication happens only on some.
def recover (s : Vault) (q : Request) : Option Vault :=
  if eligible s q ∧ (recoverOwner s q).2 ≠ none then
    (Placement.rotate q.plan.snapshot q.pools).map (install s q)
  else none

variable {s t : Vault} {q : Request}

theorem committed (ok : recover s q = some t) :
    eligible s q ∧ (recoverOwner s q).2 ≠ none ∧
    Placement.rotate s.index q.pools = some t.index ∧ t = install s q t.index := by
  unfold recover at ok
  split at ok
  · rename_i h
    obtain ⟨i,rotate,rfl⟩ := Option.map_eq_some_iff.mp ok
    have eq : q.plan.snapshot = s.index := h.1.2.2.2.2.2.2
    rw [eq] at rotate
    exact ⟨h.1,h.2,rotate,rfl⟩
  · contradiction

theorem verified (ok : recover s q = some t) :
    q.witness = some s.host.owner.history ∧
    q.plan.challenge.device ≠ q.plan.lost ∧
    s.threshold ≤ (Admission.voters (policy s q) q.votes).length ∧
    (Admission.voters (policy s q) q.votes).Nodup := by
  obtain ⟨valid,owner,_,_⟩ := committed ok
  obtain ⟨_,allowed,pinned,_⟩ := Lifecycle.recoveryGuard _ _ _ _ owner
  obtain ⟨_,_,_,_,_,_,_,_,_,_,bound⟩ := allowed
  exact ⟨pinned, Ne.symm valid.2.2.2.2.1, bound, Admission.countedOnce _⟩

theorem devicesPresent (ok : recover s q = some t) :
    q.plan.lost ≠ 0 ∧ q.plan.challenge.device ≠ 0 := by
  obtain ⟨link,allowed,_⟩ := Lifecycle.recoveryGuard _ _ _ _ (committed ok).2.1
  have target := (Admission.targetBound _ _ _ allowed).1
  exact ⟨(target.2.1 link.2.2.2.1).1, target.1⟩

-- Every counted trustee signed a statement naming the device that is blocked.
theorem trusteesNamedLost (ok : recover s q = some t) :
    s.threshold ≤ (Admission.voters (policy s q) q.votes).length ∧
    ∀ x ∈ Admission.voters (policy s q) q.votes,
      ∃ v ∈ q.votes, v.signer = x ∧ v.statement.lost = q.plan.lost := by
  refine ⟨(verified ok).2.2.1, fun x counted => ?_⟩
  obtain ⟨v, mem, ⟨_, _, stmt⟩, signer⟩ := (Admission.genuineVote _ _ _).mp counted
  exact ⟨v, mem, signer, by rw [stmt]; rfl⟩

theorem continuity (ok : recover s q = some t) :
    t.host.owner.journal.log = s.host.owner.journal.log ∧
    t.host.owner.workspace.locker.revoked = s.host.owner.workspace.locker.revoked ∧
    t.host.owner.workspace.locker.pending = [] ∧
    t.host.owner.workspace.locker.revision = s.host.owner.workspace.locker.revision + 1 ∧
    t.host.owner.nextChallenge = s.host.owner.nextChallenge + 1 := by
  obtain ⟨_,owner,_,eq⟩ := committed ok
  have bound := Lifecycle.recoveryBarrier _ _ _ _ owner
  rw [eq]
  exact ⟨bound.1,bound.2.2.2.1,bound.2.1,bound.2.2.1,bound.2.2.2.2⟩

theorem noOldClient (ok : recover s q = some t) (app : App) (ticket : Nat) :
    live t.host.clients app = none ∧ matchesTicket t.host app ticket = false ∧
    q.plan.lost ∈ t.host.clients.blockedDevices := by
  rw [(committed ok).2.2.2]
  have inactive : live (reset s.host.clients q.plan.lost) app = none := by
    by_cases lost : app.device = q.plan.lost
    · simp [reset,live,lost]
    · cases phase : s.host.clients.phase app <;> simp [reset,live,lost,phase]
  simp [install,matchesTicket,inactive]
  simp [reset]

theorem cannotRepeat (ok : recover s q = some t) : recover t q = none := by
  have before := (committed ok).1.2.2.1
  have after : t.host.clients.serial = s.host.clients.serial + 1 := by
    rw [(committed ok).2.2.2]; rfl
  have bad : ¬ eligible t q := fun h => by have := h.2.2.1; omega
  simp [recover,bad]

theorem restored (ok : recover s q = some t) (valid : Placement.Valid s.index) :
    Placement.Valid t.index ∧ (∀ k, Placement.read t.index k = Placement.read s.index k) ∧
    (∀ x ∈ Placement.slots t.index, x ∉ s.index.used) := by
  have rotated := (committed ok).2.2.1
  obtain ⟨consistent,reads⟩ := Placement.rotationValid valid rotated
  exact ⟨consistent,reads,(Placement.rotated rotated).2.2.1⟩

def update (owners : Scope → Vault) (target : Scope) (q : Request) : Scope → Vault :=
  fun other => if other = target ∧ scope (owners target).host.owner = target then
    (recover (owners target) q).getD (owners target) else owners other

theorem isolation (owners : Scope → Vault) (target other : Scope) (q : Request)
    (diff : other ≠ target) : update owners target q other = owners other := by
  simp [update,diff]

end Vaults.RecoveryProtocol
