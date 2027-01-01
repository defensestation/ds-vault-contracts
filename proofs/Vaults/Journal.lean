import Vaults.Composition
import Vaults.Counters

namespace Vaults.Journal
open Runtime Workspaces Providers

-- One non-rollback journal per domain and locker. The live portfolio and
-- independent history commitment come from the owner, never the replica.
structure Head where
  domain : Domain
  locker : Id
  history : List Id
  revision : Nat
  signing : Nat
  data : Nat
  wrap : Nat
  suite : Id
  epoch : Nat
deriving DecidableEq

structure Context where
  portfolio : Portfolio
  config : Domain → Requirements
  crypto : Crypto
  identity : Identity
  decision : Option Decision
  request : ScopedOp
  history : List Id
  locker : Id
  approved : Head
  approvedCaller : Id
  approvedOperation : ClientOp
  approvedResult : Boundary.Result

def live (c : Context) : Head :=
  let d := c.request.domain
  let w := c.portfolio d
  ⟨d, c.locker, c.history, w.locker.revision, w.locker.signingVersion,
    w.locker.dataVersion, w.locker.wrapVersion, (c.config d).suite, w.release.epoch⟩

def executeRequest (c : Context) :=
  invoke c.portfolio c.config c.crypto (some c.identity) c.decision c.request

structure Receipt where
  head : Head
  caller : Id
  op : ClientOp
  atTime : Int
  instruction : Boundary.Result
deriving DecidableEq

abbrev Log := List Receipt

def spent (log : Log) : List Id := log.map (fun e => e.op.id)

structure Anchor where
  domain : Domain
  locker : Id
  clock : Int
  log : Log

def time (c : Context) := (c.portfolio c.request.domain).release.now

def ready (a : Anchor) (c : Context) : Prop :=
  a.domain = c.request.domain ∧ a.locker = c.locker ∧ c.approved = live c ∧
  0 ≤ time c ∧ a.clock ≤ time c ∧ c.request.op.id ∉ spent a.log ∧
  a.log.length < Counters.limit ∧ c.approvedCaller = c.identity.session.subject ∧
  c.approvedOperation = c.request.op ∧ c.approvedResult = (executeRequest c).2 ∧
  (executeRequest c).2 ≠ .deny

instance (a : Anchor) (c : Context) : Decidable (ready a c) := by
  unfold ready
  infer_instance

theorem instruction {a : Anchor} {c : Context} (h : ready a c) :
    (executeRequest c).2 ≠ .deny := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ok⟩ := h
  exact ok

theorem freshTicket {a : Anchor} {c : Context} (h : ready a c) :
    c.request.op.id ∉ spent a.log := by
  obtain ⟨_, _, _, _, _, fresh, _⟩ := h
  exact fresh

def receipt (c : Context) : Receipt :=
  ⟨live c, c.identity.session.subject, c.request.op, time c, (executeRequest c).2⟩

-- An instruction may leave the host only after recording the receipt.
-- On interrupted delivery the receipt survives, with outcome unknown.
inductive Event where
  | attempt (ctx : Context) (interrupted : Bool)
  | tick (now : Int)
  | restart (disk : Log)

def restore (a : Anchor) (disk : Log) : Option Anchor :=
  if disk = a.log then some a else none

def step (a : Anchor) : Event → Anchor × Boundary.Result
  | .attempt c interrupted =>
    if ready a c then
      ({a with log := a.log ++ [receipt c], clock := time c},
        if interrupted then .deny else (executeRequest c).2)
    else (a, .deny)
  | .tick now => ({a with clock := max a.clock now}, .deny)
  | .restart disk => ((restore a disk).getD a, .deny)

-- The anchor itself is retained outside disk. Rejected snapshots are
-- discarded. A host without the anchor cannot construct this state.
theorem rejectRestore (a : Anchor) (disk : Log) (bad : disk ≠ a.log) :
    restore a disk = none := by simp [restore, bad]

theorem admission (a : Anchor) (c : Context) (b : Bool)
    (ok : (step a (.attempt c b)).2 ≠ .deny) :
    ready a c ∧ b = false ∧
    (step a (.attempt c b)).1.log = a.log ++ [receipt c] := by
  by_cases h : ready a c
  · cases b <;> simp_all [step]
  · simp [step, h] at ok

theorem authorized (a : Anchor) (c : Context) (b : Bool)
    (ok : (step a (.attempt c b)).2 ≠ .deny) :
    c.approved = live c ∧
    Composition.Authorized (c.portfolio c.request.domain) c.identity.session c.request
      (step a (.attempt c b)).2 := by
  obtain ⟨h, rfl, _⟩ := admission a c b ok
  have valid := Composition.endToEnd _ _ _ _ _ _ (instruction h)
  simp only [step, if_pos h, Bool.false_eq_true, if_false]
  exact ⟨h.2.2.1, valid.2.2.2.2.1⟩

theorem monotone (a : Anchor) (e : Event) :
    a.clock ≤ (step a e).1.clock ∧ a.log <+: (step a e).1.log := by
  cases e with
  | attempt c b =>
    by_cases h : ready a c
    · simp only [step, if_pos h]
      exact ⟨h.2.2.2.2.1, List.prefix_append _ _⟩
    · simp [step, h]
  | tick t => simp [step, Int.le_max_left]
  | restart disk => simp [step, restore]; split <;> simp

def run (a : Anchor) (es : List Event) := es.foldl (fun s e => (step s e).1) a

theorem continuity (a : Anchor) (es : List Event) :
    a.clock ≤ (run a es).clock ∧ a.log <+: (run a es).log := by
  induction es generalizing a with
  | nil => simp [run]
  | cons e es ih =>
    obtain ⟨clock, log⟩ := monotone a e
    obtain ⟨later, suffix⟩ := ih (step a e).1
    exact ⟨Int.le_trans clock later, log.trans suffix⟩

theorem noRetry (a : Anchor) (c d : Context) (b b' : Bool) (es : List Event)
    (committed : ready a c) (same : d.request.op.id = c.request.op.id) :
    let later := run (step a (.attempt c b)).1 es
    step later (.attempt d b') = (later, .deny) := by
  let first := (step a (.attempt c b)).1
  have inLog : receipt c ∈ first.log := by simp [first, step, committed]
  have kept := (continuity first es).2.mem inLog
  have used : d.request.op.id ∈ spent (run first es).log :=
    List.mem_map.mpr ⟨receipt c, kept, same.symm⟩
  have no : ¬ ready (run first es) d := fun h => freshTicket h used
  exact if_neg no

theorem noTimeRollback (a : Anchor) (es : List Event) (c : Context) (b : Bool)
    (past : time c < a.clock) : (step (run a es) (.attempt c b)).2 = .deny := by
  have no : ¬ ready (run a es) c := fun h =>
    (Int.not_le.mpr past) (Int.le_trans (continuity a es).1 h.2.2.2.2.1)
  simp [step, no]

end Vaults.Journal
