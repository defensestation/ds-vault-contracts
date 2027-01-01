import Vaults.Journal
import Vaults.Admission
import Vaults.Sync

namespace Vaults.Rounds

-- Both lanes have reserved capacity. Tick times, cohort route and service
-- failures are public inputs shared by the two compared executions.
structure Tick where
  time : Nat
  available : Bool
deriving DecidableEq

structure Budget where
  route : Nat
  width : Nat
  ordinary : Nat
  recovery : Nat

structure Queue where
  ordinary : Nat
  recovery : Nat

structure Observation where
  tick : Tick
  route : Nat
  bytes : Nat
deriving DecidableEq

def serve (slots pending : Nat) (up : Bool) :=
  if up then (Sync.batch slots pending).backlog else pending

def round (b : Budget) (t : Tick) (q load : Queue) : Queue × Observation :=
  let x := q.ordinary + load.ordinary
  let y := q.recovery + load.recovery
  let normal := Sync.batch b.ordinary x
  let restore := Sync.batch b.recovery y
  let count := (normal.real + normal.cover) + (restore.real + restore.cover)
  (⟨serve b.ordinary x t.available, serve b.recovery y t.available⟩,
    ⟨t, b.route, count * b.width⟩)

def trace (b : Budget) (load : Nat → Queue) (q : Queue) : List Tick → List Observation
  | [] => []
  | t :: ts =>
    let (next, obs) := round b t q (load t.time)
    obs :: trace b load next ts

theorem noninterference (b : Budget) (xs ys : Nat → Queue) (q r : Queue) (ts : List Tick) :
    trace b xs q ts = trace b ys r ts := by
  induction ts generalizing q r with
  | nil => rfl
  | cons t ts ih =>
    simp only [trace, round, Sync.fixedSize]
    exact congrArg (List.cons _) (ih _ _)

def capacity (slots : Nat) (ts : List Tick) :=
  (ts.filter Tick.available).length * slots

-- Only the recovery lane needs to be quiet for its existing backlog to drain.
def finish (b : Budget) (ordinary : Nat → Nat) (q : Queue) : List Tick → Queue
  | [] => q
  | t :: ts => finish b ordinary (round b t q ⟨ordinary t.time, 0⟩).1 ts

theorem residual (b : Budget) (ordinary : Nat → Nat) (q : Queue) (ts : List Tick) :
    (finish b ordinary q ts).recovery = q.recovery - capacity b.recovery ts := by
  induction ts generalizing q with
  | nil => simp [finish, capacity]
  | cons t ts ih =>
    cases up : t.available <;>
      simp [finish, ih, capacity, round, serve, Sync.batch, up, Nat.succ_mul] <;> omega

theorem recoveryProgress (b : Budget) (ordinary : Nat → Nat) (q : Queue) (ts : List Tick)
    (fair : q.recovery ≤ capacity b.recovery ts) :
    (finish b ordinary q ts).recovery = 0 := by
  rw [residual, Nat.sub_eq_zero_of_le fair]

-- A synthetic workload links actual decisions to scheduling. Counts are
-- private. They say nothing about the real byte length of a recovery package.
def workload (a : Journal.Anchor) (events : Nat → Journal.Event)
    (p : Admission.Policy) (report : Admission.Report) (votes : List Admission.Vote)
    (frames : Nat) (t : Nat) : Queue :=
  ⟨(Journal.step a (events t)).1.log.length - a.log.length,
   if (Admission.authorize p report votes).2.isSome then frames else 0⟩

theorem hiddenDecisions (b : Budget) (a : Journal.Anchor) (events : Nat → Journal.Event)
    (p : Admission.Policy) (r : Admission.Report) (vs : List Admission.Vote) (frames : Nat)
    (q : Queue) (ts : List Tick) :
    trace b (workload a events p r vs frames) q ts =
      trace b (fun _ => ⟨0,0⟩) ⟨0,0⟩ ts := noninterference _ _ _ _ _ _

-- A publication leaves at its scheduled time or not at all. Preparation time
-- can depend on the workload, so a late round is skipped, never sent late.
def publish (scheduled ready : Nat) : Option Nat :=
  if ready < scheduled then some scheduled else none

theorem onSchedule {scheduled ready t : Nat} (h : publish scheduled ready = some t) :
    t = scheduled := by
  unfold publish at h
  split at h <;> simp_all

theorem preparationHidden {scheduled r₁ r₂ t₁ t₂ : Nat}
    (h₁ : publish scheduled r₁ = some t₁) (h₂ : publish scheduled r₂ = some t₂) : t₁ = t₂ := by
  rw [onSchedule h₁, onSchedule h₂]

theorem lateSkipped {scheduled ready : Nat} (late : scheduled ≤ ready) :
    publish scheduled ready = none := by
  simp [publish, Nat.not_lt.mpr late]

-- When every workload is ready in time, all workloads look the same.
theorem inTime {scheduled r₁ r₂ : Nat} (h₁ : r₁ < scheduled) (h₂ : r₂ < scheduled) :
    publish scheduled r₁ = publish scheduled r₂ := by
  simp [publish, h₁, h₂]

-- Limit. A skipped round is visible and can depend on the workload. Only a
-- preparation bound that holds for every workload removes this signal.
theorem skipCanLeak : ∃ scheduled r₁ r₂, publish scheduled r₁ ≠ publish scheduled r₂ :=
  ⟨1, 0, 1, by decide⟩

end Vaults.Rounds
