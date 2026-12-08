import ModernClassifierTrainedMeasurement

/-!
# Bounded checks for initialized training and final measurement

The initialization checks reduce only projections of the existing state record. For each method,
empty training followed by measurement with batch size zero reduces the empty sequence and uses
the existing batching-error theorem. No classifier initializer entries, graph, optimizer update
or predictions are numerically evaluated.

The remaining checks have explicit hypothetical premises about actual training or measurement
results. They discriminate measuring a stale initial checkpoint, confusing training and
measurement failures, changing a thrown error/token, and accepting a nonfinite row. They do not
establish that those premises occur. The row/rate check follows the complete measurement of the
same returned checkpoint and the evaluation set's own target function.
-/

namespace ModernClassifierTrainedMeasurementChecks

open Spec TorchLean
open TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer
open ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch)
open ModernClassifierMeasurement (ImageSample MeasurementFailure)
open ModernClassifierTrainedMeasurement

/-- A rejected batching request is retained by the actual complete test-error function. -/
private theorem finalTestError_zero {τ : Shape} {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (name : String) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (final : TrainingState cfg State) :
    finalTestError name 0 stream evaluationSet final =
      .error (.rows (.batching s!"{name}: batchSize must be > 0")) := by
  unfold finalTestError ModernClassifierMeasurement.testError
    ModernClassifierMeasurement.checkpointEvaluation
  rw [ModernClassifierMeasurement.completeRows_zero] <;> rfl

/-- The start contains exactly the designated tensors and corresponding optimizer initializer. -/
theorem adam_initialization_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) :
    (adamStart B hB cfg setting).size = B ∧
      (adamStart B hB cfg setting).tensors =
        ModernClassifierInitialization.initialState B hB cfg ∧
      (adamStart B hB cfg setting).optimizerStates =
        ModernClassifierInitialization.adamInitialStates B hB cfg setting :=
  ⟨rfl, rfl, rfl⟩

/-- No training batches: preserve the initialized state/counter and retain the measurement error.
This reduces the empty sequence and batching rejection, not the classifier. -/
theorem adam_empty_training_rejected_measurement_check {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32) (g : SeedCounter)
    (name : String) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (s : Void IO.RealWorld) :
    adamTrainedMeasurement B hB cfg setting lam g [] name 0 stream evaluationSet s =
      EST.Out.ok
        (.ok ((([], adamStart B hB cfg setting), g),
          .error (.rows (.batching s!"{name}: batchSize must be > 0")))) s := by
  apply (adamTrainedMeasurement_result_iff B hB cfg setting lam g []
    name 0 stream evaluationSet s s (([], adamStart B hB cfg setting), g)
    (.error (.rows (.batching s!"{name}: batchSize must be > 0")))).2
  exact ⟨by rfl,
    finalTestError_zero (cfg := cfg) (State := (AdamFamily Binary32))
      name stream evaluationSet (adamStart B hB cfg setting)⟩

/-- The start contains exactly the designated tensors and corresponding optimizer initializer. -/
theorem adamW_initialization_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32) :
    (adamWStart B hB cfg setting).size = B ∧
      (adamWStart B hB cfg setting).tensors =
        ModernClassifierInitialization.initialState B hB cfg ∧
      (adamWStart B hB cfg setting).optimizerStates =
        ModernClassifierInitialization.adamWInitialStates B hB cfg setting :=
  ⟨rfl, rfl, rfl⟩

/-- No training batches: preserve the initialized state/counter and retain the measurement error.
This reduces the empty sequence and batching rejection, not the classifier. -/
theorem adamW_empty_training_rejected_measurement_check {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32) (g : SeedCounter)
    (name : String) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (s : Void IO.RealWorld) :
    adamWTrainedMeasurement B hB cfg setting g [] name 0 stream evaluationSet s =
      EST.Out.ok
        (.ok ((([], adamWStart B hB cfg setting), g),
          .error (.rows (.batching s!"{name}: batchSize must be > 0")))) s := by
  apply (adamWTrainedMeasurement_result_iff B hB cfg setting g []
    name 0 stream evaluationSet s s (([], adamWStart B hB cfg setting), g)
    (.error (.rows (.batching s!"{name}: batchSize must be > 0")))).2
  exact ⟨by rfl,
    finalTestError_zero (cfg := cfg) (State := (AdamWFamily Binary32))
      name stream evaluationSet (adamWStart B hB cfg setting)⟩

/-- The start contains exactly the designated tensors and corresponding optimizer initializer. -/
theorem sgd_initialization_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (β : Binary32) :
    (sgdStart B hB cfg β).size = B ∧
      (sgdStart B hB cfg β).tensors =
        ModernClassifierInitialization.initialState B hB cfg ∧
      (sgdStart B hB cfg β).optimizerStates =
        ModernClassifierInitialization.sgdInitialStates B hB cfg β :=
  ⟨rfl, rfl, rfl⟩

/-- No training batches: preserve the initialized state/counter and retain the measurement error.
This reduces the empty sequence and batching rejection, not the classifier. -/
theorem sgd_empty_training_rejected_measurement_check {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32) (g : SeedCounter)
    (name : String) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (s : Void IO.RealWorld) :
    sgdTrainedMeasurement B hB cfg α lam η β g [] name 0 stream evaluationSet s =
      EST.Out.ok
        (.ok ((([], sgdStart B hB cfg β), g),
          .error (.rows (.batching s!"{name}: batchSize must be > 0")))) s := by
  apply (sgdTrainedMeasurement_result_iff B hB cfg α lam η β g []
    name 0 stream evaluationSet s s (([], sgdStart B hB cfg β), g)
    (.error (.rows (.batching s!"{name}: batchSize must be > 0")))).2
  exact ⟨by rfl,
    finalTestError_zero (cfg := cfg) (State := Optim.MomentumSGD.State)
      name stream evaluationSet (sgdStart B hB cfg β)⟩

/-- The start contains exactly the designated tensors and corresponding optimizer initializer. -/
theorem sgdw_initialization_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (β : Binary32) :
    (sgdwStart B hB cfg β).size = B ∧
      (sgdwStart B hB cfg β).tensors =
        ModernClassifierInitialization.initialState B hB cfg ∧
      (sgdwStart B hB cfg β).optimizerStates =
        ModernClassifierInitialization.sgdwInitialStates B hB cfg β :=
  ⟨rfl, rfl, rfl⟩

/-- No training batches: preserve the initialized state/counter and retain the measurement error.
This reduces the empty sequence and batching rejection, not the classifier. -/
theorem sgdw_empty_training_rejected_measurement_check {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32) (g : SeedCounter)
    (name : String) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (s : Void IO.RealWorld) :
    sgdwTrainedMeasurement B hB cfg α lam η β g [] name 0 stream evaluationSet s =
      EST.Out.ok
        (.ok ((([], sgdwStart B hB cfg β), g),
          .error (.rows (.batching s!"{name}: batchSize must be > 0")))) s := by
  apply (sgdwTrainedMeasurement_result_iff B hB cfg α lam η β g []
    name 0 stream evaluationSet s s (([], sgdwStart B hB cfg β), g)
    (.error (.rows (.batching s!"{name}: batchSize must be > 0")))).2
  exact ⟨by rfl,
    finalTestError_zero (cfg := cfg) (State := Optim.MomentumSGD.State)
      name stream evaluationSet (sgdwStart B hB cfg β)⟩

section AdamW

variable {τ : Shape} (B : Nat) (hB : 0 < B)
  (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
  (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
  (stream : SampleStream (ImageSample τ))
  (evaluationSet : AdamW.EvaluationSet stream.size 10)
  (s s' : Void IO.RealWorld)

/-- If actual training returns a final checkpoint whose error is one while the initial
checkpoint's error is zero, the composed action returns one and cannot return the stale zero.
The two measurement equations and training equation are hypothetical, not computed here. -/
theorem stale_initial_error_check
    (records : List StepRecord) (final : TrainingState cfg (AdamWFamily Binary32))
    (next : SeedCounter)
    (trained : ModernClassifierSeededSequence.adamWSequence cfg
      (adamWStart B hB cfg setting) g batches s = EST.Out.ok (.ok ((records, final), next)) s')
    (initialMeasured : finalTestError name batchSize stream evaluationSet
      (adamWStart B hB cfg setting) = .ok 0)
    (finalMeasured : finalTestError name batchSize stream evaluationSet final = .ok 1) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (((records, final), next), .ok 1)) s' ∧
      adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s ≠
        EST.Out.ok (.ok (((records, final), next), .ok 0)) s' := by
  refine ⟨(adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok 1)).2
      ⟨trained, finalMeasured⟩, ?_⟩
  intro stale
  have staleMeasured := (adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok 0)).1 stale
  have different : finalTestError name batchSize stream evaluationSet
      (adamWStart B hB cfg setting) ≠
      finalTestError name batchSize stream evaluationSet final := by
    rw [initialMeasured, finalMeasured]
    intro same
    exact (zero_ne_one : (0 : ℚ) ≠ 1) (Except.ok.inj same)
  exact different (initialMeasured.trans staleMeasured.2.symm)

/-- A training failure at position one retains its objective failure and yields no measurement.
The training-failure premise is hypothetical. -/
theorem training_failure_no_measurement_check
    (failure : ModernClassifierObjective.ObjectiveFailure)
    (failed : ModernClassifierSeededSequence.adamWSequence cfg
      (adamWStart B hB cfg setting) g batches s =
        EST.Out.ok (.error { index := 1, failure := .objective failure }) s') :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.error { index := 1, failure := .objective failure }) s' ∧
      ∀ (trained : TrainedResult cfg (AdamWFamily Binary32))
        (measurement : Except (MeasurementFailure stream.size) ℚ),
        adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s ≠
          EST.Out.ok (.ok (trained, measurement)) s' := by
  have propagated := (adamWTrainedMeasurement_training_failure_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s'
    { index := 1, failure := .objective failure }).2 failed
  refine ⟨propagated, ?_⟩
  intro trained measurement measured
  rw [propagated] at measured
  cases measured

/-- An actual measurement rejection retains its example index/reason and the completed
training result; it cannot become an outer training failure. Both return premises are hypothetical. -/
theorem measurement_failure_retained_check
    (records : List StepRecord) (final : TrainingState cfg (AdamWFamily Binary32))
    (next : SeedCounter) (position : Fin stream.size)
    (trained : ModernClassifierSeededSequence.adamWSequence cfg
      (adamWStart B hB cfg setting) g batches s = EST.Out.ok (.ok ((records, final), next)) s')
    (rejected : finalTestError name batchSize stream evaluationSet final =
      .error (.row (position, .nonfinite))) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (((records, final), next), .error (.row (position, .nonfinite)))) s' ∧
      ∀ failure : SequenceFailure BatchFailure,
        adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s ≠
          EST.Out.ok (.error failure) s' := by
  have retained := (adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' ((records, final), next)
    (.error (.row (position, .nonfinite)))).2 ⟨trained, rejected⟩
  refine ⟨retained, ?_⟩
  intro failure relabelled
  rw [retained] at relabelled
  cases relabelled

/-- A thrown training IO error keeps its error and token. The throw is not established here. -/
theorem thrown_error_check (e : IO.Error)
    (thrown : ModernClassifierSeededSequence.adamWSequence cfg
      (adamWStart B hB cfg setting) g batches s = EST.Out.error e s') :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
      EST.Out.error e s' :=
  (adamWTrainedMeasurement_throw_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' e).2 thrown

/-- A hypothetical nonfinite complete row at this final checkpoint precludes successful
whole-action measurement. No rejected row can be omitted to obtain a rate. -/
theorem nonfinite_row_no_success_check
    (records : List StepRecord) (final : TrainingState cfg (AdamWFamily Binary32))
    (next : SeedCounter) (value : ℚ) (rows : Fin stream.size → ModernTop1.ScoreRow)
    (complete : ModernClassifierMeasurement.completeRows name batchSize stream cfg
      final.size final.positive final.tensors = .ok rows)
    (position : Fin stream.size) (nonfinite : rows position = .nonfinite) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s ≠
      EST.Out.ok (.ok (((records, final), next), .ok value)) s' := by
  intro returned
  have actual := (adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok value)).1 returned
  obtain ⟨result, evaluated, _⟩ :=
    finalTestError_ok (cfg := cfg) (State := AdamWFamily Binary32) (final := final) actual.2
  exact ModernClassifierMeasurement.checkpointEvaluation_nonfinite
    (cfg := cfg) (sourceBatch := final.size) (sourcePositive := final.positive)
    (checkpoint := final.tensors) (s := evaluationSet)
    complete position nonfinite result evaluated

/-- Whole-action success fixes the record count, coefficient counter, complete prediction rows
and target function used for the rate. Success itself is a hypothesis. -/
theorem rate_and_rows_check
    (records : List StepRecord) (final : TrainingState cfg (AdamWFamily Binary32))
    (next : SeedCounter) (value : ℚ)
    (returned : adamWTrainedMeasurement B hB cfg setting g batches
      name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (((records, final), next), .ok value)) s') :
    records.length = batches.length ∧ next.seed = g.seed ∧
      next.counter = g.counter + 24 * records.length ∧
      ∃ (result : ModernTop1.Evaluation stream.size)
        (rows : Fin stream.size → ModernTop1.ScoreRow),
        ModernClassifierMeasurement.completeRows name batchSize stream cfg
          final.size final.positive final.tensors = .ok rows ∧
        result.target = evaluationSet.target ∧
        (∀ position, ModernTop1.rowTop1 (rows position) = .ok (result.prediction position)) ∧
        value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  obtain ⟨_, chronology, nextEq, _, result, evaluated, rate⟩ :=
    adamWTrainedMeasurement_success B hB cfg setting g batches name batchSize stream
      evaluationSet s s' records final next value returned
  have retained := ModernClassifierSeededSequence.prepared_chronology_result
    (cfg := cfg) (State := AdamWFamily Binary32)
    (optimize := adamWOptimize (Δ := SeedCounter) cfg)
    (action := adamWAction (Δ := SeedCounter) cfg)
    (start := adamWStart B hB cfg setting) (final := final) (g := g) (next := next)
    (batches := batches) (s := s) (s' := s') (records := records) chronology nextEq
  obtain ⟨rows, complete, _, target, predicted, _⟩ :=
    ModernClassifierMeasurement.checkpointEvaluation_spec
      (cfg := cfg) (sourceBatch := final.size) (sourcePositive := final.positive)
      (checkpoint := final.tensors) (s := evaluationSet) evaluated
  exact ⟨retained.1, retained.2.2.2.1, retained.2.2.2.2,
    result, rows, complete, target, predicted, rate⟩

end AdamW

end ModernClassifierTrainedMeasurementChecks

#print axioms ModernClassifierTrainedMeasurement.adamTrainedMeasurement_success
#print axioms ModernClassifierTrainedMeasurement.adamWTrainedMeasurement_success
#print axioms ModernClassifierTrainedMeasurement.sgdTrainedMeasurement_success
#print axioms ModernClassifierTrainedMeasurement.sgdwTrainedMeasurement_success
#print axioms ModernClassifierTrainedMeasurement.adamWTrainedMeasurement_training_failure_iff
#print axioms ModernClassifierTrainedMeasurement.adamWTrainedMeasurement_throw_iff
#print axioms ModernClassifierTrainedMeasurementChecks.stale_initial_error_check
#print axioms ModernClassifierTrainedMeasurementChecks.nonfinite_row_no_success_check
#print axioms ModernClassifierTrainedMeasurementChecks.rate_and_rows_check
