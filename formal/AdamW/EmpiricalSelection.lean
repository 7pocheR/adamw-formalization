import AdamW.EmpiricalMetric
import AdamW.CheckpointScan
import AdamW.BinaryCheckpointScan

/-! Strict chronological selection of paired accepted metric captures. Both
metrics use the same original rows. The complete declared consecutive epoch
family is checked, and the original numerical choice is retained even when its
ordering disagrees with exact-count selection. No execution is authenticated. -/

namespace AdamW.EmpiricalSelection

open EmpiricalTensor EmpiricalClassification ExperimentComparisons

variable {n classes batches checkpoints : Nat}

structure Capture (batches : Nat) where
  epoch : Nat
  sizes : Fin batches → Nat
  identifiers : Fin batches → List String
  indices : Fin batches → Tensor
  targets : Fin batches → Tensor
  ranks : Fin batches → Tensor
  scores : Fin batches → Tensor
  words : ClassificationMetric → List MetricArithmetic.StepWords
  final : ClassificationMetric → MetricArithmetic.Scalar

def Capture.observation (capture : Capture batches) (expected : EvaluationSet n classes) :=
  EmpiricalScoredBatches.projectObservation expected capture.sizes capture.identifiers
    capture.indices capture.targets capture.ranks capture.scores

def Capture.metric (capture : Capture batches) (expected : EvaluationSet n classes)
    (metric : ClassificationMetric) :=
  EmpiricalMetric.projectMetric expected capture.sizes capture.identifiers
    capture.indices capture.targets capture.ranks capture.scores metric
    (capture.words metric) (capture.final metric)

structure Pair (n classes : Nat) where
  predictions : RankedPredictions n classes
  top1 : MetricArithmetic.Result
  top5 : MetricArithmetic.Result

def Pair.metric (pair : Pair n classes) : ClassificationMetric → MetricArithmetic.Result
  | .top1 => pair.top1
  | .top5 => pair.top5

def projectPair (expected : EvaluationSet n classes) (capture : Capture batches) :
    Option (Pair n classes) := do
  let predictions ← capture.observation expected
  let top1 ← capture.metric expected .top1
  let top5 ← capture.metric expected .top5
  pure ⟨predictions, top1, top5⟩

theorem projectPair_eq_some (expected : EvaluationSet n classes) (capture : Capture batches)
    (pair : Pair n classes) :
    projectPair expected capture = some pair ↔
      capture.observation expected = some pair.predictions ∧
      capture.metric expected .top1 = some pair.top1 ∧
      capture.metric expected .top5 = some pair.top5 := by
  cases pair
  cases hp : capture.observation expected <;>
    cases h1 : capture.metric expected .top1 <;>
    cases h5 : capture.metric expected .top5 <;>
    simp [projectPair, hp, h1, h5]

theorem projectPair_sound (expected : EvaluationSet n classes) (capture : Capture batches)
    (pair : Pair n classes) (accepted : projectPair expected capture = some pair) :
    capture.observation expected = some pair.predictions ∧
      ∀ metric, (pair.metric metric).originalWord = capture.final metric ∧
        BinaryFloat.toRat (capture.final metric) = some (pair.metric metric).value ∧
        (pair.metric metric).exact = 100 * (checkedCounts expected pair.predictions).rate metric ∧
        (pair.metric metric).discrepancy = (pair.metric metric).value - (pair.metric metric).exact := by
  obtain ⟨hp, h1, h5⟩ := (projectPair_eq_some _ _ _).mp accepted
  refine ⟨hp, fun metric => ?_⟩
  have hm : capture.metric expected metric = some (pair.metric metric) := by
    cases metric <;> assumption
  obtain ⟨predictions, B, ho, _hb, _len, _replay, word, value, exactMetric, gap⟩ :=
    EmpiricalMetric.projectMetric_sound expected capture.sizes capture.identifiers
      capture.indices capture.targets capture.ranks capture.scores metric
      (capture.words metric) (capture.final metric) (pair.metric metric) hm
  have same : predictions = pair.predictions := Option.some.inj (ho.symm.trans hp)
  exact ⟨word, value, same ▸ exactMetric, gap⟩

def projectEpoch (expected : EvaluationSet n classes) (epoch : Nat) (capture : Capture batches) :
    Option (Pair n classes) :=
  if capture.epoch = epoch then projectPair expected capture else none

theorem projectEpoch_eq_some (expected : EvaluationSet n classes) (epoch : Nat)
    (capture : Capture batches) (pair : Pair n classes) :
    projectEpoch expected epoch capture = some pair ↔
      capture.epoch = epoch ∧ projectPair expected capture = some pair := by
  by_cases h : capture.epoch = epoch <;> simp [projectEpoch, h]

/-- Indices name all declared consecutive epochs of this invocation. A resumed
suffix starts at its supplied start epoch; no earlier incumbent is inferred. -/
def projectRun (expected : EvaluationSet n classes) (startEpoch : Nat)
    (captures : Fin checkpoints → Capture batches) : Option (Fin checkpoints → Pair n classes) :=
  collectFin fun i => projectEpoch expected (startEpoch + i.val) (captures i)

theorem projectRun_eq_some (expected : EvaluationSet n classes) (startEpoch : Nat)
    (captures : Fin checkpoints → Capture batches) (pairs : Fin checkpoints → Pair n classes) :
    projectRun expected startEpoch captures = some pairs ↔
      ∀ i, (captures i).epoch = startEpoch + i.val ∧
        projectPair expected (captures i) = some (pairs i) := by
  simp only [projectRun, collectFin_eq_some, projectEpoch_eq_some]

def asCurve {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (plan : CheckpointPlan unit checkpoints) (pairs : Fin checkpoints → Pair n classes) :
    Curve expected plan := ⟨fun i => (pairs i).predictions⟩

def orderAgrees {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (plan : CheckpointPlan unit checkpoints) (pairs : Fin checkpoints → Pair n classes) : Bool :=
  CheckpointScan.checkOrder plan.eligible (fun i => (pairs i).top1.value)
    ((asCurve expected plan pairs).rate .top1)

structure Selected (n classes checkpoints : Nat) where
  index : Fin checkpoints
  epoch : Nat
  pair : Pair n classes
  exactPolicyAgrees : Bool

/-- The guard reports compatibility; it does not filter observations or change
which numerical checkpoint is selected when it fails. -/
def select {unit : BudgetUnit} (expected : EvaluationSet n classes) (startEpoch : Nat)
    (plan : CheckpointPlan unit checkpoints) (captures : Fin checkpoints → Capture batches) :
    Option (Selected n classes checkpoints) := do
  let pairs ← projectRun expected startEpoch captures
  let i ← CheckpointScan.indexed plan.eligible (fun i => (pairs i).top1.value)
  pure ⟨i, startEpoch + i.val, pairs i, orderAgrees expected plan pairs⟩

theorem select_sound {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (startEpoch : Nat) (plan : CheckpointPlan unit checkpoints)
    (captures : Fin checkpoints → Capture batches) (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected) :
    ∃ pairs : Fin checkpoints → Pair n classes,
      projectRun expected startEpoch captures = some pairs ∧
      (∀ i, (captures i).epoch = startEpoch + i.val ∧
        projectPair expected (captures i) = some (pairs i)) ∧
      CheckpointScan.indexed plan.eligible (fun i => (pairs i).top1.value) = some selected.index ∧
      selected.epoch = startEpoch + selected.index.val ∧
      selected.pair = pairs selected.index ∧
      selected.exactPolicyAgrees = orderAgrees expected plan pairs := by
  unfold select at accepted
  cases hp : projectRun expected startEpoch captures with
  | none => simp [hp] at accepted
  | some pairs =>
      simp only [hp, Bind.bind, Pure.pure, Option.bind] at accepted
      cases hi : CheckpointScan.indexed plan.eligible (fun i => (pairs i).top1.value) with
      | none => simp [hi] at accepted
      | some i =>
          simp only [hi, Bind.bind, Pure.pure, Option.bind] at accepted
          cases Option.some.inj accepted
          exact ⟨pairs, rfl, (projectRun_eq_some _ _ _ _).mp hp, hi, rfl, rfl, rfl⟩

theorem selected_original_pair {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (startEpoch : Nat) (plan : CheckpointPlan unit checkpoints)
    (captures : Fin checkpoints → Capture batches) (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected) :
    (captures selected.index).epoch = selected.epoch ∧
      projectPair expected (captures selected.index) = some selected.pair := by
  obtain ⟨pairs, _hp, allPairs, _hi, epoch, pair, _guard⟩ :=
    select_sound _ _ _ _ _ accepted
  rw [epoch, pair]
  exact allPairs selected.index

theorem selected_minimum {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (startEpoch : Nat) (plan : CheckpointPlan unit checkpoints)
    (captures : Fin checkpoints → Capture batches) (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected) :
    ∃ pairs, projectRun expected startEpoch captures = some pairs ∧
      selected.index ∈ plan.eligible ∧
      (∀ i ∈ plan.eligible, selected.pair.top1.value ≤ (pairs i).top1.value) ∧
      (∀ i ∈ plan.eligible, (pairs i).top1.value = selected.pair.top1.value → selected.index ≤ i) := by
  obtain ⟨pairs, hp, _allPairs, hi, _epoch, pair, _guard⟩ := select_sound _ _ _ _ _ accepted
  rw [CheckpointScan.indexed_eq_firstMinimum] at hi
  obtain ⟨hm, first⟩ := (firstIndex_eq_some_iff _ _).mp hi
  have minimum := (mem_minimizers_iff _ _ _).mp hm
  refine ⟨pairs, hp, minimum.1, ?_, ?_⟩
  · simpa only [pair] using minimum.2
  · intro i he tie
    apply first i
    apply (mem_minimizers_iff _ _ _).mpr
    refine ⟨he, fun j hj => ?_⟩
    change (pairs i).top1.value ≤ (pairs j).top1.value
    rw [tie, pair]
    exact minimum.2 j hj

theorem selected_exact_policy {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (startEpoch : Nat) (plan : CheckpointPlan unit checkpoints)
    (captures : Fin checkpoints → Capture batches) (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected)
    (agrees : selected.exactPolicyAgrees = true) :
    ∃ pairs, projectRun expected startEpoch captures = some pairs ∧
      (asCurve expected plan pairs).selectedCheckpoint .top1 = some selected.index ∧
      (asCurve expected plan pairs).selectedReport .top1 .top5 =
        some (selected.index, selected.pair.top5.exact / 100) := by
  obtain ⟨pairs, hp, allPairs, hi, _epoch, pair, guard⟩ := select_sound _ _ _ _ _ accepted
  have checked : orderAgrees expected plan pairs = true := guard.symm.trans agrees
  have policy := CheckpointScan.indexed_curve_of_checkOrder
    (asCurve expected plan pairs) .top1 (fun i => (pairs i).top1.value) checked
  have selectedIndex := policy.symm.trans hi
  refine ⟨pairs, hp, selectedIndex, ?_⟩
  have exact5 := (projectPair_sound expected (captures selected.index)
    (pairs selected.index) (allPairs selected.index).2).2 .top5
  have ratio : selected.pair.top5.exact / 100 =
      (asCurve expected plan pairs).rate .top5 selected.index := by
    rw [pair, show (pairs selected.index).top5.exact =
      100 * (checkedCounts expected (pairs selected.index).predictions).rate .top5 from exact5.2.2.1]
    change (100 * (checkedCounts expected (pairs selected.index).predictions).rate .top5) / 100 =
      (checkedCounts expected (pairs selected.index).predictions).rate .top5
    ring
  rw [ratio]
  exact Curve.selectedReport_at_checkpoint _ _ _ selectedIndex

/-- Direct comparison of the original captured top-1 words selects the same
index as the decoded-value importer. Finiteness and decoder agreement follow
from the paired metric checks, rather than a separate comparison premise. -/
theorem selected_original_word_scan {unit : BudgetUnit} (expected : EvaluationSet n classes)
    (startEpoch : Nat) (plan : CheckpointPlan unit checkpoints)
    (captures : Fin checkpoints → Capture batches) (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected) :
    BinaryCheckpointScan.indexed plan.eligible (fun i => (captures i).final .top1) =
      some selected.index := by
  obtain ⟨pairs, _hp, allPairs, hi, _epoch, _pair, _guard⟩ := select_sound _ _ _ _ _ accepted
  rw [BinaryCheckpointScan.indexed_eq_rational plan.eligible
    (fun i => (captures i).final .top1) (fun i => (pairs i).top1.value) ?_]
  · exact hi
  · intro i _eligible
    exact ((projectPair_sound expected (captures i) (pairs i) (allPairs i).2).2 .top1).2.1

/-- The released positive-infinity initialization selects the same original
word and checkpoint payload. No finite replacement for the sentinel is used. -/
theorem selected_original_infinity_scan {unit : BudgetUnit}
    (expected : EvaluationSet n classes) (startEpoch : Nat)
    (plan : CheckpointPlan unit checkpoints) (captures : Fin checkpoints → Capture batches)
    (selected : Selected n classes checkpoints)
    (accepted : select expected startEpoch plan captures = some selected) :
    BinaryCheckpointScan.fromInfinity (fun i => (captures i).final .top1)
        (CheckpointScan.chronological plan.eligible) =
      ⟨(captures selected.index).final .top1, some selected.index⟩ := by
  obtain ⟨pairs, _hp, allPairs, hi, _epoch, _pair, _guard⟩ :=
    select_sound _ _ _ _ _ accepted
  rw [BinaryCheckpointScan.fromInfinity_eq_rational
    (fun i => (captures i).final .top1) (fun i => (pairs i).top1.value)
    (CheckpointScan.chronological plan.eligible) ?_]
  · change BinaryCheckpointScan.ofOption (fun i => (captures i).final .top1)
      (CheckpointScan.indexed plan.eligible (fun i => (pairs i).top1.value)) = _
    rw [hi]
    rfl
  · intro i _member
    exact ((projectPair_sound expected (captures i) (pairs i) (allPairs i).2).2 .top1).2.1

end AdamW.EmpiricalSelection
