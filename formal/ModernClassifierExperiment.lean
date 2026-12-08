import ModernClassifierLabelledData
import ModernClassifierTrajectoryLoss

/-!
# The labelled-data classifier experiment

Each method first generates one complete training pass from its supplied typed dataset.
Only successful preparation calls the existing initialized trained-measurement action,
using the other dataset's own sample stream and evaluation set. The existing
`withTrajectory` then retains the entire result and adds its recorded-loss measurement.

The two measurement outcomes remain separate: either may fail after training succeeds.
Preparation failures occur before the training action; sequence failures and thrown IO
errors preserve their contents and world-token results. Success statements are conditional
on this complete action returning, not on independently supplied batches or measurements.
Zero training batch size is a preparation failure. Zero test batch size remains the
existing checkpoint-measurement failure after successful training.

Training preparation and the coefficient history are deterministic. They do not describe
mutable runtime random consumption, establish independent training/test data, or authenticate
native execution. Initializer seeds remain in the configuration and the coefficient counter
is a separate input. Typed contents are supplied; byte decoding and preprocessing association
are not established here. A single pass is not an identified paper epoch or schedule.
Stored binary32 trajectory loss is not final-model training risk or exact-real arithmetic.
No empirical comparison or historical execution follows from this composition.
-/

namespace ModernClassifierExperiment

open Spec TorchLean TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch (io_bind_ok io_bind_error)
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch prepare)
open ModernClassifierMeasurement (MeasurementFailure)
open ModernClassifierTrainedMeasurement
open ModernClassifierLabelledData (Dataset UniqueIds stream evaluationSet trainingBatches
  trainingPass TrainingBatch)
open ModernClassifierTrajectoryLoss (withTrajectory trajectoryLoss LossMeaning)

/-- Preserve the original preparation or indexed training failure, without converting
one into the other or returning a fictitious training result. -/
inductive Failure where
  | preparation (reason : ModernClassifierLabelledData.BatchFailure)
  | training (reason : SequenceFailure ModernClassifierTrainingBatch.BatchFailure)

/-- The existing complete measured result, paired with its separately retained trajectory outcome. -/
abbrev Result (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) (n : Nat) :=
  MeasuredResult cfg State n ×
    Except ModernClassifierTrajectoryLoss.Failure (List AdamW.MatchedLoss.BatchLoss × ℚ)

section Composition

variable {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}

/-- Private composition only; all public callers below fix the actual initialized action. -/
private def execute
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n))) : IO (Except Failure (Result cfg State n)) :=
  match prepared with
  | .error failure => pure (.error (.preparation failure))
  | .ok batches =>
      action batches >>= fun outcome => pure (match outcome with
        | .error failure => .error (.training failure)
        | .ok result => .ok (withTrajectory result))

private theorem execute_world
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n))) (s : Void IO.RealWorld) :
    execute prepared action s =
      match prepared with
      | .error failure => EST.Out.ok (.error (.preparation failure)) s
      | .ok batches =>
          match action batches s with
          | .error e token => EST.Out.error e token
          | .ok (.error failure) token => EST.Out.ok (.error (.training failure)) token
          | .ok (.ok result) token => EST.Out.ok (.ok (withTrajectory result)) token := by
  cases prepared with
  | error failure => rfl
  | ok batches =>
      dsimp only [execute]
      cases h : action batches s with
      | error e token => exact io_bind_error h
      | ok outcome token =>
          cases outcome with
          | error failure => exact io_bind_ok h
          | ok result => exact io_bind_ok h

private theorem execute_result_iff
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n)))
    (s s' : Void IO.RealWorld) (result : MeasuredResult cfg State n)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    execute prepared action s = EST.Out.ok (.ok (result, trajectory)) s' ↔
      ∃ batches, prepared = .ok batches ∧
        action batches s = EST.Out.ok (.ok result) s' ∧
        trajectoryLoss result.1.1.1 = trajectory := by
  constructor
  · intro returned
    rw [execute_world] at returned
    cases hp : prepared with
    | error failure =>
        simp only [hp] at returned <;> cases returned
    | ok batches =>
        cases ha : action batches s with
        | error e token =>
            simp only [hp, ha] at returned <;> cases returned
        | ok outcome token =>
            cases outcome with
            | error failure =>
                simp only [hp, ha] at returned <;> cases returned
            | ok actual =>
                simp only [hp, ha] at returned
                injection returned with houtcome htoken
                have hpair : withTrajectory actual = (result, trajectory) :=
                  Except.ok.inj houtcome
                have same : actual = result := congrArg Prod.fst hpair
                have measured : trajectoryLoss actual.1.1.1 = trajectory :=
                  congrArg Prod.snd hpair
                subst result
                subst s'
                refine ⟨batches, ?_, ?_, measured⟩
                · simpa only [hp] using hp
                · simpa only [ha] using ha
  · rintro ⟨batches, hprepared, returned, measured⟩
    rw [execute_world, hprepared]
    dsimp only
    rw [returned]
    cases measured
    rfl

private theorem execute_preparation_failure_iff
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n)))
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    execute prepared action s = EST.Out.ok (.error (.preparation failure)) s' ↔
      prepared = .error failure ∧ s = s' := by
  cases hp : prepared with
  | error reason => simp [execute_world, hp]
  | ok batches =>
      cases ha : action batches s with
      | error e token => simp [execute_world, hp, ha]
      | ok outcome token => cases outcome <;> simp [execute_world, hp, ha]

private theorem execute_training_failure_iff
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n)))
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    execute prepared action s = EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, prepared = .ok batches ∧
        action batches s = EST.Out.ok (.error failure) s' := by
  cases hp : prepared with
  | error reason => simp [execute_world, hp]
  | ok batches =>
      cases ha : action batches s with
      | error e token => simp [execute_world, hp, ha]
      | ok outcome token => cases outcome <;> simp [execute_world, hp, ha]

private theorem execute_throw_iff
    (prepared : Except ModernClassifierLabelledData.BatchFailure (List DataBatch))
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg State n)))
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    execute prepared action s = EST.Out.error e s' ↔
      ∃ batches, prepared = .ok batches ∧
        action batches s = EST.Out.error e s' := by
  cases hp : prepared with
  | error reason => simp [execute_world, hp]
  | ok batches =>
      cases ha : action batches s with
      | error error token => simp [execute_world, hp, ha]
      | ok outcome token => cases outcome <;> simp [execute_world, hp, ha]

end Composition

/-- One retained generated pass suffices to reuse the existing positionwise row theorem
and coverage results. Equal values at different positions are not merged. -/
theorem generated_pass {train : Dataset} {name : String} {batchSize : Nat}
    {batches : List DataBatch} (prepared : trainingBatches train name batchSize = .ok batches) :
    ∃ retained : List (TrainingBatch train.size),
      trainingPass train name batchSize = .ok retained ∧
      retained.map (TrainingBatch.data train) = batches ∧
      (retained.map TrainingBatch.entries).toArray.flatten =
        Array.ofFn (fun position : Fin train.size =>
          (position, ModernClassifierLabelledData.sample (train.entry position))) ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + batchSize - 1) / batchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length)
        (row : Fin retained[index].entries.size),
        ∃ position : index * batchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * batchSize + row.val, position⟩
          (retained[index].data train).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data train).images row =
            ModernClassifierMeasurement.classifierImage (train.entry original).image := by
  obtain ⟨retained, pass, same⟩ :=
    ModernClassifierLabelledData.trainingBatches_ok_iff.mp prepared
  have sizes := ModernClassifierLabelledData.trainingBatches_sizes prepared
  refine ⟨retained, pass, same,
    ModernClassifierLabelledData.trainingPass_coverage pass,
    ModernClassifierLabelledData.trainingPass_positions pass,
    ModernClassifierLabelledData.trainingBatches_labels prepared,
    sizes.1, sizes.2, ?_⟩
  intro index below row
  obtain ⟨position, atPosition, label, image, target, oneHot⟩ :=
    ModernClassifierLabelledData.trainingPass_row pass index below row
  exact ⟨position, label, image⟩

/-- This is only the preparation success domain; it asserts no runtime success. -/
theorem preparation_success_iff (train : Dataset) (name : String) (batchSize : Nat) :
    (∃ batches, trainingBatches train name batchSize = .ok batches) ↔
      0 < batchSize ∧ 0 < train.size :=
  ModernClassifierLabelledData.trainingBatches_success_iff train name batchSize

/-- Generate the actual training pass, run initialized adam, and retain both measurements. -/
def adam (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg (AdamFamily Binary32) test.size)) :=
  execute (trainingBatches train trainName trainBatchSize)
    (fun batches => adamTrainedMeasurement B hB cfg setting lam g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique))

/-- Exact successful-return characterization, including either measurement failure. -/
theorem adam_result_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (result : MeasuredResult cfg (AdamFamily Binary32) test.size)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok (result, trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        adamTrainedMeasurement B hB cfg setting lam g batches
          testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique) s =
          EST.Out.ok (.ok result) s' ∧
        trajectoryLoss result.1.1.1 = trajectory := by
  unfold adam
  exact execute_result_iff _ _ s s' result trajectory

/-- Preparation fails before the training action, with the original token. -/
theorem adam_preparation_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  unfold adam
  exact execute_preparation_failure_iff _ _ s s' failure

/-- The original indexed training failure and its actual world transition are retained. -/
theorem adam_training_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamSequence cfg lam
          (adamStart B hB cfg setting) g batches s =
          EST.Out.ok (.error failure) s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg (AdamFamily Binary32) test.size)) :=
    fun batches => adamTrainedMeasurement B hB cfg setting lam g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_training_failure_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' failure).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamTrainedMeasurement_training_failure_iff B hB cfg setting lam g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamTrainedMeasurement_training_failure_iff B hB cfg setting lam g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).2 returned⟩

/-- The actual thrown IO error and token are not converted to preparation or measurement errors. -/
theorem adam_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamSequence cfg lam
          (adamStart B hB cfg setting) g batches s = EST.Out.error e s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg (AdamFamily Binary32) test.size)) :=
    fun batches => adamTrainedMeasurement B hB cfg setting lam g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_throw_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' e).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamTrainedMeasurement_throw_iff B hB cfg setting lam g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamTrainedMeasurement_throw_iff B hB cfg setting lam g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).2 returned⟩

/-- Whole-action success determines the generated input, initialized chronology, actual
final checkpoint, next coefficient counter and both unchanged measurement outcomes. -/
theorem adam_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.adamSequence cfg lam
          (adamStart B hB cfg setting) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) (adamStart B hB cfg setting)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, trained, loss⟩ :=
    (adam_result_iff B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' (((records, final), next), measurement) trajectory).1 returned
  have actual := (adamTrainedMeasurement_result_iff B hB cfg setting lam g batches
    testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
    s s' ((records, final), next) measurement).1 trained
  have chronology := (ModernClassifierSeededSequence.adamSequence_ok_iff
    cfg lam (adamStart B hB cfg setting) g batches s s' records final next).1 actual.1
  have sizes : records.map StepRecord.size = batches.map DataBatch.size :=
    chronology.1.sizes.trans (ModernClassifierSeededSequence.prepare_sizes g batches)
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual.1, chronology.1, chronology.2, sizes, count, actual.2, loss⟩

/-- Both meanings follow from the two successful outcomes in this whole return.
Neither the checkpoint measurement nor the trajectory equation is supplied separately. -/
theorem adam_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    (∃ evaluated : ModernTop1.Evaluation test.size,
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream test) (evaluationSet test testNonempty testUnique) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
      LossMeaning records decoded mean ∧
      AdamW.MatchedLoss.totalExamples decoded = train.size := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    adam_success B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := (AdamFamily Binary32)) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Generate the actual training pass, run initialized adamW, and retain both measurements. -/
def adamW (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg (AdamWFamily Binary32) test.size)) :=
  execute (trainingBatches train trainName trainBatchSize)
    (fun batches => adamWTrainedMeasurement B hB cfg setting g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique))

/-- Exact successful-return characterization, including either measurement failure. -/
theorem adamW_result_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (result : MeasuredResult cfg (AdamWFamily Binary32) test.size)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok (result, trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        adamWTrainedMeasurement B hB cfg setting g batches
          testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique) s =
          EST.Out.ok (.ok result) s' ∧
        trajectoryLoss result.1.1.1 = trajectory := by
  unfold adamW
  exact execute_result_iff _ _ s s' result trajectory

/-- Preparation fails before the training action, with the original token. -/
theorem adamW_preparation_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  unfold adamW
  exact execute_preparation_failure_iff _ _ s s' failure

/-- The original indexed training failure and its actual world transition are retained. -/
theorem adamW_training_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamWSequence cfg
          (adamWStart B hB cfg setting) g batches s =
          EST.Out.ok (.error failure) s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg (AdamWFamily Binary32) test.size)) :=
    fun batches => adamWTrainedMeasurement B hB cfg setting g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_training_failure_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' failure).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamWTrainedMeasurement_training_failure_iff B hB cfg setting g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamWTrainedMeasurement_training_failure_iff B hB cfg setting g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).2 returned⟩

/-- The actual thrown IO error and token are not converted to preparation or measurement errors. -/
theorem adamW_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamWSequence cfg
          (adamWStart B hB cfg setting) g batches s = EST.Out.error e s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg (AdamWFamily Binary32) test.size)) :=
    fun batches => adamWTrainedMeasurement B hB cfg setting g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_throw_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' e).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamWTrainedMeasurement_throw_iff B hB cfg setting g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (adamWTrainedMeasurement_throw_iff B hB cfg setting g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).2 returned⟩

/-- Whole-action success determines the generated input, initialized chronology, actual
final checkpoint, next coefficient counter and both unchanged measurement outcomes. -/
theorem adamW_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.adamWSequence cfg
          (adamWStart B hB cfg setting) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) (adamWStart B hB cfg setting)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, trained, loss⟩ :=
    (adamW_result_iff B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' (((records, final), next), measurement) trajectory).1 returned
  have actual := (adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
    s s' ((records, final), next) measurement).1 trained
  have chronology := (ModernClassifierSeededSequence.adamWSequence_ok_iff
    cfg (adamWStart B hB cfg setting) g batches s s' records final next).1 actual.1
  have sizes : records.map StepRecord.size = batches.map DataBatch.size :=
    chronology.1.sizes.trans (ModernClassifierSeededSequence.prepare_sizes g batches)
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual.1, chronology.1, chronology.2, sizes, count, actual.2, loss⟩

/-- Both meanings follow from the two successful outcomes in this whole return.
Neither the checkpoint measurement nor the trajectory equation is supplied separately. -/
theorem adamW_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    (∃ evaluated : ModernTop1.Evaluation test.size,
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream test) (evaluationSet test testNonempty testUnique) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
      LossMeaning records decoded mean ∧
      AdamW.MatchedLoss.totalExamples decoded = train.size := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    adamW_success B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := (AdamWFamily Binary32)) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Generate the actual training pass, run initialized sgd, and retain both measurements. -/
def sgd (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg Optim.MomentumSGD.State test.size)) :=
  execute (trainingBatches train trainName trainBatchSize)
    (fun batches => sgdTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique))

/-- Exact successful-return characterization, including either measurement failure. -/
theorem sgd_result_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (result : MeasuredResult cfg Optim.MomentumSGD.State test.size)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok (result, trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        sgdTrainedMeasurement B hB cfg α lam η β g batches
          testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique) s =
          EST.Out.ok (.ok result) s' ∧
        trajectoryLoss result.1.1.1 = trajectory := by
  unfold sgd
  exact execute_result_iff _ _ s s' result trajectory

/-- Preparation fails before the training action, with the original token. -/
theorem sgd_preparation_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  unfold sgd
  exact execute_preparation_failure_iff _ _ s s' failure

/-- The original indexed training failure and its actual world transition are retained. -/
theorem sgd_training_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdSequence cfg α lam η
          (sgdStart B hB cfg β) g batches s =
          EST.Out.ok (.error failure) s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg Optim.MomentumSGD.State test.size)) :=
    fun batches => sgdTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_training_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' failure).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdTrainedMeasurement_training_failure_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdTrainedMeasurement_training_failure_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).2 returned⟩

/-- The actual thrown IO error and token are not converted to preparation or measurement errors. -/
theorem sgd_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdSequence cfg α lam η
          (sgdStart B hB cfg β) g batches s = EST.Out.error e s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg Optim.MomentumSGD.State test.size)) :=
    fun batches => sgdTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_throw_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' e).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdTrainedMeasurement_throw_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdTrainedMeasurement_throw_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).2 returned⟩

/-- Whole-action success determines the generated input, initialized chronology, actual
final checkpoint, next coefficient counter and both unchanged measurement outcomes. -/
theorem sgd_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.sgdSequence cfg α lam η
          (sgdStart B hB cfg β) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) (sgdStart B hB cfg β)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, trained, loss⟩ :=
    (sgd_result_iff B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' (((records, final), next), measurement) trajectory).1 returned
  have actual := (sgdTrainedMeasurement_result_iff B hB cfg α lam η β g batches
    testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
    s s' ((records, final), next) measurement).1 trained
  have chronology := (ModernClassifierSeededSequence.sgdSequence_ok_iff
    cfg α lam η (sgdStart B hB cfg β) g batches s s' records final next).1 actual.1
  have sizes : records.map StepRecord.size = batches.map DataBatch.size :=
    chronology.1.sizes.trans (ModernClassifierSeededSequence.prepare_sizes g batches)
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual.1, chronology.1, chronology.2, sizes, count, actual.2, loss⟩

/-- Both meanings follow from the two successful outcomes in this whole return.
Neither the checkpoint measurement nor the trajectory equation is supplied separately. -/
theorem sgd_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    (∃ evaluated : ModernTop1.Evaluation test.size,
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream test) (evaluationSet test testNonempty testUnique) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
      LossMeaning records decoded mean ∧
      AdamW.MatchedLoss.totalExamples decoded = train.size := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    sgd_success B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Generate the actual training pass, run initialized sgdw, and retain both measurements. -/
def sgdw (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg Optim.MomentumSGD.State test.size)) :=
  execute (trainingBatches train trainName trainBatchSize)
    (fun batches => sgdwTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique))

/-- Exact successful-return characterization, including either measurement failure. -/
theorem sgdw_result_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (result : MeasuredResult cfg Optim.MomentumSGD.State test.size)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok (result, trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        sgdwTrainedMeasurement B hB cfg α lam η β g batches
          testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique) s =
          EST.Out.ok (.ok result) s' ∧
        trajectoryLoss result.1.1.1 = trajectory := by
  unfold sgdw
  exact execute_result_iff _ _ s s' result trajectory

/-- Preparation fails before the training action, with the original token. -/
theorem sgdw_preparation_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  unfold sgdw
  exact execute_preparation_failure_iff _ _ s s' failure

/-- The original indexed training failure and its actual world transition are retained. -/
theorem sgdw_training_failure_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdwSequence cfg α lam η
          (sgdwStart B hB cfg β) g batches s =
          EST.Out.ok (.error failure) s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg Optim.MomentumSGD.State test.size)) :=
    fun batches => sgdwTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_training_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' failure).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdwTrainedMeasurement_training_failure_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdwTrainedMeasurement_training_failure_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' failure).2 returned⟩

/-- The actual thrown IO error and token are not converted to preparation or measurement errors. -/
theorem sgdw_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdwSequence cfg α lam η
          (sgdwStart B hB cfg β) g batches s = EST.Out.error e s' := by
  let action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (MeasuredResult cfg Optim.MomentumSGD.State test.size)) :=
    fun batches => sgdwTrainedMeasurement B hB cfg α lam η β g batches
      testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
  refine (execute_throw_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (n := test.size) (trainingBatches train trainName trainBatchSize) action
    s s' e).trans ?_
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdwTrainedMeasurement_throw_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).1 returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (sgdwTrainedMeasurement_throw_iff B hB cfg α lam η β g batches
        testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
        s s' e).2 returned⟩

/-- Whole-action success determines the generated input, initialized chronology, actual
final checkpoint, next coefficient counter and both unchanged measurement outcomes. -/
theorem sgdw_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η
          (sgdwStart B hB cfg β) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) (sgdwStart B hB cfg β)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, trained, loss⟩ :=
    (sgdw_result_iff B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' (((records, final), next), measurement) trajectory).1 returned
  have actual := (sgdwTrainedMeasurement_result_iff B hB cfg α lam η β g batches
    testName testBatchSize (stream test) (evaluationSet test testNonempty testUnique)
    s s' ((records, final), next) measurement).1 trained
  have chronology := (ModernClassifierSeededSequence.sgdwSequence_ok_iff
    cfg α lam η (sgdwStart B hB cfg β) g batches s s' records final next).1 actual.1
  have sizes : records.map StepRecord.size = batches.map DataBatch.size :=
    chronology.1.sizes.trans (ModernClassifierSeededSequence.prepare_sizes g batches)
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual.1, chronology.1, chronology.2, sizes, count, actual.2, loss⟩

/-- Both meanings follow from the two successful outcomes in this whole return.
Neither the checkpoint measurement nor the trajectory equation is supplied separately. -/
theorem sgdw_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    (∃ evaluated : ModernTop1.Evaluation test.size,
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream test) (evaluationSet test testNonempty testUnique) cfg
        final.size final.positive final.tensors = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
      LossMeaning records decoded mean ∧
      AdamW.MatchedLoss.totalExamples decoded = train.size := by
  obtain ⟨batches, prepared, actual, chronology, counter, sizes, count, measured, loss⟩ :=
    sgdw_success B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

end ModernClassifierExperiment
