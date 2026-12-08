import ModernClassifierPreprocessedExperiment

/-!
The partial-final-batch and preparation-failure checks reuse the existing batching
and Experiment results; their tensors are not numerically evaluated. The final
check is conditional on an actual complete experiment return, not a fabricated
training or measurement witness. Scalar and coordinate reductions are in the
separate PreprocessingChecks module.
-/

namespace ModernClassifierPreprocessedExperimentChecks

open Spec TorchLean TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierSeededSequence (DataBatch)
open ModernClassifierTrainedMeasurement
open ModernClassifierLabelledData
open ModernClassifierPreprocessing
open ModernClassifierPreprocessedExperiment

private def threeEntries (image : TorchLean.Tensor Binary32 [3, 32, 32]) : Dataset where
  size := 3
  entry index := ⟨image, (![7, 3, 7] : Fin 3 → Fin 10) index,
    (!["first", "second", "third"] : Fin 3 → String) index⟩

private theorem validationNonempty (test : Dataset) (state : SeedCounter)
    (positive : 0 < test.size) : 0 < (validationDataset test state).1.size :=
  Nat.lt_of_lt_of_eq (k := (validationDataset test state).1.size)
    positive (validationDataset_size test state).symm

private def preparedCheckpointEvaluation {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (name : String) (batchSize testSize : Nat) (testEntry : Fin testSize → Example)
    (state : SeedCounter) (testNonempty : 0 < testSize)
    (testUnique : UniqueIds ⟨testSize, testEntry⟩) (final : TrainingState cfg State) :
    Except (ModernClassifierMeasurement.MeasurementFailure testSize)
      (ModernTop1.Evaluation testSize) :=
  let test : Dataset := ⟨testSize, testEntry⟩
  let original : AdamW.EvaluationSet testSize 10 :=
    evaluationSet test testNonempty testUnique
  ModernClassifierMeasurement.checkpointEvaluation name batchSize
    (stream (validationDataset test state).1) original cfg
    final.size final.positive final.tensors

/-- Actual preprocessing followed by actual-length collation retains a final
one-example batch after a full two-example batch. No success is assumed. -/
theorem partial_final_batch (image : TorchLean.Tensor Binary32 [3, 32, 32])
    (augmentation : SeedCounter) :
    ∃ retained : List (TrainingBatch 3),
      trainingPass (trainingDataset (threeEntries image) augmentation).1 "train" 2 =
        .ok retained ∧
      retained.length = 2 ∧
      (retained.map (fun batch =>
        (batch.data (trainingDataset (threeEntries image) augmentation).1).size)).sum = 3 ∧
      ∀ below : 1 < retained.length,
        (retained[1].data (trainingDataset (threeEntries image) augmentation).1).size = 1 := by
  let data := (trainingDataset (threeEntries image) augmentation).1
  obtain ⟨retained, pass⟩ := (trainingPass_success_iff data "train" 2).2
    ⟨by decide, by change 0 < 3; decide⟩
  have count : retained.length = 2 := by
    calc
      retained.length = (data.size + 2 - 1) / 2 := trainingPass_count pass
      _ = 2 := by change (3 + 2 - 1) / 2 = 2; decide
  have total : (retained.map (fun batch => (batch.data data).size)).sum = 3 :=
    trainingPass_total_size pass
  refine ⟨retained, pass, count, total, ?_⟩
  intro below
  obtain ⟨emitted, inside, batched, same⟩ := trainingPass_batch pass 1 below
  have emittedSize : emitted[(1 : Nat)].size = 1 := by
    have positive : 0 < emitted[(1 : Nat)].size :=
      (ModernEvaluationBatchCoverage.batches_batch_size batched 1 inside).1
    have upper : emitted[(1 : Nat)].size ≤ 1 := by
      apply Nat.le_of_not_gt
      intro extra
      obtain ⟨position, _⟩ :=
        ModernEvaluationBatchCoverage.indexed_batches_getElem batched 1 1 inside extra
      change 3 < 3 at position
      exact (Nat.lt_irrefl 3) position
    exact Nat.le_antisymm upper (Nat.succ_le_of_lt positive)
  change retained[1].entries.size = 1
  rw [same]
  exact emittedSize

theorem prepared_state_before_failure (image : TorchLean.Tensor Binary32 [3, 32, 32]) :
    (trainingDataset (threeEntries image) ⟨7, 13⟩).2 = ⟨7, 22⟩ ∧
      trainingBatches (trainingDataset (threeEntries image) ⟨7, 13⟩).1 "train" 0 =
        .error (.batching "train: batchSize must be > 0") :=
  ⟨trainingDataset_state _ _,
    trainingBatches_error_iff.mpr (trainingPass_zero _ _)⟩

section Failures

variable (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (adamSetting : AdamSetting Binary32) (adamWSetting : AdamWSetting Binary32)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)

/-- All four actual callers retain the pure preprocessing post-state on a later
preparation failure and preserve the initial world token. -/
theorem zero_batch_retains_preparation :
    adam B hB cfg adamSetting lam generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok ((trainingDataset train generators.augmentation).2, (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))) s ∧
    adamW B hB cfg adamWSetting generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok ((trainingDataset train generators.augmentation).2, (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))) s ∧
    sgd B hB cfg α lam η β generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok ((trainingDataset train generators.augmentation).2, (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))) s ∧
    sgdw B hB cfg α lam η β generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok ((trainingDataset train generators.augmentation).2, (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))) s := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have failed : trainingBatches (trainingDataset train generators.augmentation).1 trainName 0 =
      .error (.batching s!"{trainName}: batchSize must be > 0") :=
    trainingBatches_error_iff.mpr (trainingPass_zero _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply (adam_return_iff B hB cfg adamSetting lam generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s s (trainingDataset train generators.augmentation).2
      (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))).2
    refine ⟨rfl, ?_⟩
    exact (ModernClassifierExperiment.adam_preparation_failure_iff
      B hB cfg adamSetting lam generators.shake (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName 0 testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · apply (adamW_return_iff B hB cfg adamWSetting generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s s (trainingDataset train generators.augmentation).2
      (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))).2
    refine ⟨rfl, ?_⟩
    exact (ModernClassifierExperiment.adamW_preparation_failure_iff
      B hB cfg adamWSetting generators.shake (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName 0 testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · apply (sgd_return_iff B hB cfg α lam η β generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s s (trainingDataset train generators.augmentation).2
      (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))).2
    refine ⟨rfl, ?_⟩
    exact (ModernClassifierExperiment.sgd_preparation_failure_iff
      B hB cfg α lam η β generators.shake (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName 0 testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · apply (sgdw_return_iff B hB cfg α lam η β generators train test
      trainName 0 testName testBatchSize testNonempty testUnique s s (trainingDataset train generators.augmentation).2
      (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0")))).2
    refine ⟨rfl, ?_⟩
    exact (ModernClassifierExperiment.sgdw_preparation_failure_iff
      B hB cfg α lam η β generators.shake (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName 0 testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩

end Failures

/-- A conditional IO-error check: the original error and its actual token
propagate; no pair containing a fabricated post-state is returned. -/
theorem thrown_error_has_no_pair
    (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (error : IO.Error)
    (thrown : ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake
      (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName trainBatchSize testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) s =
        EST.Out.error error s') :
    sgd B hB cfg α lam η β generators train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.error error s' ∧
    (trainingDataset train generators.augmentation).2.counter = generators.augmentation.counter + 3 * train.size := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  exact ⟨(sgd_throw_iff B hB cfg α lam η β generators train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' error).2 thrown,
    (trainingDataset_counter train generators.augmentation).2⟩

/-- Conditional on this actual complete action, both reported quantities refer
to its own trained checkpoint and records, with the original complete count. -/
theorem actual_adam_measurements
    (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs)
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adam B hB cfg setting lam generators train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    (∃ evaluated : ModernTop1.Evaluation test.size,
      preparedCheckpointEvaluation testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
    ModernClassifierTrajectoryLoss.LossMeaning records decoded mean ∧
    AdamW.MatchedLoss.totalExamples decoded = train.size :=
  adam_measurements B hB cfg setting lam generators train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post records final next testError decoded mean returned

end ModernClassifierPreprocessedExperimentChecks
