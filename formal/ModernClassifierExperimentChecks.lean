import ModernClassifierExperiment
import ModernClassifierLabelledDataChecks

/-!
These checks reduce only input positions, labels, sizes and preparation errors.
The existing five-example finite checks are reused, not reimplemented.
Statements about a successful classifier action are conditional on that actual
whole action returning; no numerical classifier run or training witness is fabricated.
The two datasets in the last check have separate identities and different labels;
this distinguishes their data flow without asserting statistical independence.
-/

namespace ModernClassifierExperimentChecks

open Spec TorchLean TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierSeededSequence (DataBatch)
open ModernClassifierMeasurement (MeasurementFailure)
open ModernClassifierTrainedMeasurement
open ModernClassifierLabelledData
open ModernClassifierExperiment
open ModernClassifierTrajectoryLoss (LossMeaning trajectoryLoss)

section Preparation

variable (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (adamSetting : AdamSetting Binary32) (adamWSetting : AdamWSetting Binary32)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)

/-- The training batch-size check precedes every actual method and preserves the world token.
This includes an empty training dataset, because zero size has the loader's priority. -/
theorem zero_batch_stops_all :
    adam B hB cfg adamSetting lam g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s ∧
    adamW B hB cfg adamWSetting g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s ∧
    sgd B hB cfg α lam η β g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s ∧
    sgdw B hB cfg α lam η β g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s := by
  have failed : trainingBatches train trainName 0 =
      .error (.batching s!"{trainName}: batchSize must be > 0") :=
    trainingBatches_error_iff.mpr (trainingPass_zero train trainName)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (adam_preparation_failure_iff B hB cfg adamSetting lam g train test
      trainName 0 testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · exact (adamW_preparation_failure_iff B hB cfg adamWSetting g train test
      trainName 0 testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · exact (sgd_preparation_failure_iff B hB cfg α lam η β g train test
      trainName 0 testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩
  · exact (sgdw_preparation_failure_iff B hB cfg α lam η β g train test
      trainName 0 testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: batchSize must be > 0")).2 ⟨failed, rfl⟩

/-- Positive batching of an empty source returns the exact loader error before training. -/
theorem empty_training_stops_all (trainBatchSize : Nat)
    (positive : 0 < trainBatchSize) (empty : train.size = 0) :
    adam B hB cfg adamSetting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s ∧
    adamW B hB cfg adamWSetting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s ∧
    sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s ∧
    sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s := by
  have failed : trainingBatches train trainName trainBatchSize =
      .error (.batching s!"{trainName}: empty sample stream") :=
    trainingBatches_error_iff.mpr
      (trainingPass_empty train trainName trainBatchSize positive empty)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (adam_preparation_failure_iff B hB cfg adamSetting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: empty sample stream")).2 ⟨failed, rfl⟩
  · exact (adamW_preparation_failure_iff B hB cfg adamWSetting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: empty sample stream")).2 ⟨failed, rfl⟩
  · exact (sgd_preparation_failure_iff B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: empty sample stream")).2 ⟨failed, rfl⟩
  · exact (sgdw_preparation_failure_iff B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
      (.batching s!"{trainName}: empty sample stream")).2 ⟨failed, rfl⟩

end Preparation

/-- Reuse the existing reductions, including the same position, image and identifier
whose label changes from 7 to 1. The existential witnesses are the existing finite datasets. -/
theorem existing_finite_inputs
    (image : Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ original modified : Dataset,
      (trainingBatches original "train" 2).map (fun batches => batches.map DataBatch.size) =
        .ok [2, 2, 1] ∧
      (trainingBatches original "train" 2).map
        (fun batches => batches.map fun batch => List.ofFn fun row => (batch.labels row).val) =
        .ok [[7, 3], [7, 5], [7]] ∧
      (trainingBatches modified "train" 2).map
        (fun batches => batches.map fun batch => List.ofFn fun row => (batch.labels row).val) =
        .ok [[7, 3], [1, 5], [7]] ∧
      ∃ (oldPosition : Fin original.size) (newPosition : Fin modified.size),
        oldPosition.val = 2 ∧ newPosition.val = 2 ∧
        (original.entry oldPosition).image = (modified.entry newPosition).image ∧
        (original.entry oldPosition).exampleId = (modified.entry newPosition).exampleId ∧
        (original.entry oldPosition).label = 7 ∧ (modified.entry newPosition).label = 1 := by
  refine ⟨_, _, ModernClassifierLabelledDataChecks.shorter_final_sizes_check image,
    ModernClassifierLabelledDataChecks.repeated_labels_retained_check image,
    ModernClassifierLabelledDataChecks.changed_training_label_check image, ?_⟩
  have changed := ModernClassifierLabelledDataChecks.changed_evaluation_label_check image
  exact ⟨(2 : Fin 5), (2 : Fin 5), rfl, rfl,
    changed.1, changed.2.1, changed.2.2.1, changed.2.2.2.1⟩

section ActualInputs

variable (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter)
    (test : Dataset) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)

/-- The reused shorter-final-batch example reaches the actual initialized action unchanged,
conditional only on a whole caller return. Arbitrary measurement failures are permitted. -/
theorem shorter_final_caller_check
    (image : Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ train : Dataset,
      (trainingBatches train "train" 2).map (fun batches => batches.map DataBatch.size) =
        .ok [2, 2, 1] ∧
      ∀ (s s' : Void IO.RealWorld) (result : MeasuredResult cfg (AdamFamily Binary32) test.size)
        (trajectory : Except ModernClassifierTrajectoryLoss.Failure
          (List AdamW.MatchedLoss.BatchLoss × ℚ)),
        adam B hB cfg setting lam g train test
          "train" 2 testName testBatchSize testNonempty testUnique s =
            EST.Out.ok (.ok (result, trajectory)) s' →
        ∃ batches, trainingBatches train "train" 2 = .ok batches ∧
          batches.map DataBatch.size = [2, 2, 1] ∧
          adamTrainedMeasurement B hB cfg setting lam g batches testName testBatchSize
            (stream test) (evaluationSet test testNonempty testUnique) s =
              EST.Out.ok (.ok result) s' := by
  obtain ⟨train, modified, sizes, labels, changed, position⟩ := existing_finite_inputs image
  refine ⟨train, sizes, ?_⟩
  intro s s' result trajectory returned
  obtain ⟨batches, prepared, actual, loss⟩ :=
    (adam_result_iff B hB cfg setting lam g train test
      "train" 2 testName testBatchSize testNonempty testUnique
      s s' result trajectory).1 returned
  have actualSizes : batches.map DataBatch.size = [2, 2, 1] := by
    rw [prepared] at sizes
    exact Except.ok.inj sizes
  exact ⟨batches, prepared, actualSizes, actual⟩

/-- Changing the existing finite example's label is visible in the actual consumed list,
including the shorter final batch; it cannot remain only metadata beside the action. -/
theorem changed_label_caller_check
    (image : Tensor Binary32 ModernEvaluationCollation.imageShape) :
    ∃ original modified : Dataset,
      (trainingBatches original "train" 2).map
        (fun batches => batches.map fun batch => List.ofFn fun row => (batch.labels row).val) =
          .ok [[7, 3], [7, 5], [7]] ∧
      (∃ (oldPosition : Fin original.size) (newPosition : Fin modified.size),
        oldPosition.val = 2 ∧ newPosition.val = 2 ∧
        (original.entry oldPosition).image = (modified.entry newPosition).image ∧
        (original.entry oldPosition).exampleId = (modified.entry newPosition).exampleId ∧
        (original.entry oldPosition).label = 7 ∧ (modified.entry newPosition).label = 1) ∧
      ∀ (s s' : Void IO.RealWorld) (result : MeasuredResult cfg (AdamFamily Binary32) test.size)
        (trajectory : Except ModernClassifierTrajectoryLoss.Failure
          (List AdamW.MatchedLoss.BatchLoss × ℚ)),
        adam B hB cfg setting lam g modified test
          "train" 2 testName testBatchSize testNonempty testUnique s =
            EST.Out.ok (.ok (result, trajectory)) s' →
        ∃ batches, trainingBatches modified "train" 2 = .ok batches ∧
          batches.map (fun batch => List.ofFn fun row => (batch.labels row).val) =
            [[7, 3], [1, 5], [7]] ∧
          adamTrainedMeasurement B hB cfg setting lam g batches testName testBatchSize
            (stream test) (evaluationSet test testNonempty testUnique) s =
              EST.Out.ok (.ok result) s' := by
  obtain ⟨original, modified, sizes, labels, changed, position⟩ := existing_finite_inputs image
  refine ⟨original, modified, labels, position, ?_⟩
  intro s s' result trajectory returned
  obtain ⟨batches, prepared, actual, loss⟩ :=
    (adam_result_iff B hB cfg setting lam g modified test
      "train" 2 testName testBatchSize testNonempty testUnique
      s s' result trajectory).1 returned
  have actualLabels :
      batches.map (fun batch => List.ofFn fun row => (batch.labels row).val) =
        [[7, 3], [1, 5], [7]] := by
    rw [prepared] at changed
    exact Except.ok.inj changed
  exact ⟨batches, prepared, actualLabels, actual⟩

end ActualInputs

private def singleton (image : Tensor Binary32 ModernEvaluationCollation.imageShape)
    (label : Fin 10) (identifier : String) : Dataset where
  size := 1
  entry := fun _ => ⟨image, label, identifier⟩

private theorem singleton_unique
    (image : Tensor Binary32 ModernEvaluationCollation.imageShape)
    (label : Fin 10) (identifier : String) : UniqueIds (singleton image label identifier) := by
  change Function.Injective (fun _ : Fin 1 => identifier)
  intro i j equal
  exact Subsingleton.elim i j

/-- Distinct train/test contents flow to different computations. From the whole return,
the recorded training count is one and the test error uses the test label 9 at the
returned final checkpoint, not the training label 2. -/
theorem distinct_inputs_check
    (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter)
    (trainImage testImage : Tensor Binary32 ModernEvaluationCollation.imageShape)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adamW B hB cfg setting g
      (singleton trainImage 2 "train-example") (singleton testImage 9 "test-example")
      "train" 1 "test" 1 (by change 0 < 1; decide)
        (singleton_unique testImage 9 "test-example") s =
        EST.Out.ok (.ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    (∃ batches, trainingBatches (singleton trainImage 2 "train-example") "train" 1 = .ok batches ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten = [2] ∧
      ModernClassifierSeededSequence.adamWSequence cfg (adamWStart B hB cfg setting)
        g batches s = EST.Out.ok (.ok ((records, final), next)) s') ∧
    (∃ evaluated : ModernTop1.Evaluation 1,
      ModernClassifierMeasurement.checkpointEvaluation "test" 1
        (stream (singleton testImage 9 "test-example"))
        (evaluationSet (singleton testImage 9 "test-example") (by change 0 < 1; decide)
          (singleton_unique testImage 9 "test-example")) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet (singleton testImage 9 "test-example") (by change 0 < 1; decide)
          (singleton_unique testImage 9 "test-example")) evaluated.prediction) ∧
    (evaluationSet (singleton testImage 9 "test-example") (by change 0 < 1; decide)
      (singleton_unique testImage 9 "test-example")).target (0 : Fin 1) = 9 ∧
    LossMeaning records decoded mean ∧
    (records.map StepRecord.size).sum = 1 ∧
    AdamW.MatchedLoss.totalExamples decoded = 1 := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    adamW_success B hB cfg setting g
      (singleton trainImage 2 "train-example") (singleton testImage 9 "test-example")
      "train" 1 "test" 1 (by change 0 < 1; decide)
        (singleton_unique testImage 9 "test-example")
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have labels := trainingBatches_labels prepared
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  simp only [singleton] at count
  refine ⟨⟨batches, prepared, ?_, actual⟩,
    finalTestError_ok (cfg := cfg) (State := (AdamWFamily Binary32)) (final := final) measured, rfl,
    meaning, count, meaning.denominator.trans count⟩
  simpa only [singleton, List.ofFn_succ, List.ofFn_zero] using labels

section IndependentMeasurements

variable (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)

/-- Conditional whole-action consequence: a failed test measurement does not erase
a successful trajectory measurement or the returned training records and count. -/
theorem test_failure_retains_loss_check (failure : MeasurementFailure test.size)
    (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((((records, final), next), .error failure), .ok (decoded, mean))) s') :
    finalTestError testName testBatchSize (stream test)
      (evaluationSet test testNonempty testUnique) final = .error failure ∧
    LossMeaning records decoded mean ∧ AdamW.MatchedLoss.totalExamples decoded = train.size := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    sgd_success B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.error failure) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨measured, meaning, meaning.denominator.trans count⟩

/-- Conditional whole-action consequence: trajectory failure keeps its exact diagnostic
without erasing the successful test measurement at the returned final state. -/
theorem loss_failure_retains_test_check (failure : ModernClassifierTrajectoryLoss.Failure)
    (testError : ℚ)
    (returned : sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((((records, final), next), .ok testError), .error failure)) s') :
    trajectoryLoss records = .error failure ∧
    ∃ evaluated : ModernTop1.Evaluation test.size,
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream test) (evaluationSet test testNonempty testUnique) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    sgdw_success B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.error failure) returned
  exact ⟨loss,
    finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) measured⟩

/-- A zero test batch size retains the existing post-training measurement failure.
It is not silently reclassified as a training-input preparation failure. -/
theorem zero_test_batch_is_measurement_failure_check
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName 0 testNonempty testUnique s =
        EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    measurement = .error (.rows (.batching s!"{testName}: batchSize must be > 0")) ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    sgd_success B hB cfg α lam η β g train test
      trainName trainBatchSize testName 0 testNonempty testUnique
      s s' records final next measurement trajectory returned
  have failed : finalTestError testName 0 (stream test)
      (evaluationSet test testNonempty testUnique) final =
        .error (.rows (.batching s!"{testName}: batchSize must be > 0")) := by
    unfold finalTestError ModernClassifierMeasurement.testError
      ModernClassifierMeasurement.checkpointEvaluation
    rw [ModernClassifierMeasurement.completeRows_zero] <;> rfl
  exact ⟨measured.symm.trans failed, loss⟩

end IndependentMeasurements

#print axioms zero_batch_stops_all
#print axioms empty_training_stops_all
#print axioms existing_finite_inputs
#print axioms shorter_final_caller_check
#print axioms changed_label_caller_check
#print axioms distinct_inputs_check
#print axioms test_failure_retains_loss_check
#print axioms loss_failure_retains_test_check
#print axioms zero_test_batch_is_measurement_failure_check
#print axioms ModernClassifierExperiment.adam_success
#print axioms ModernClassifierExperiment.adamW_success
#print axioms ModernClassifierExperiment.sgd_success
#print axioms ModernClassifierExperiment.sgdw_success
#print axioms ModernClassifierExperiment.adam_measurements
#print axioms ModernClassifierExperiment.adamW_measurements
#print axioms ModernClassifierExperiment.sgd_measurements
#print axioms ModernClassifierExperiment.sgdw_measurements

end ModernClassifierExperimentChecks
