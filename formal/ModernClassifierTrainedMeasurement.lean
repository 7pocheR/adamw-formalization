import ModernClassifierInitialization
import ModernClassifierSeededSequence
import ModernClassifierMeasurement

/-!
# Measurement of the final state of initialized classifier training

Each public method constructs the existing `TrainingState` from
`ModernClassifierInitialization.initialState` and its corresponding optimizer initializer,
then calls the concrete seeded sequence. On success it measures the returned state's own
size, positivity proof and tensors with the same configuration through the existing complete
`ModernClassifierMeasurement.testError`.

The existing seeded result `((records, final), next)` is retained alongside the measurement
`Except`. An outer training failure contains the unchanged sequence failure and no measurement.
An inner measurement failure retains its original content and the successful training result.
A thrown training IO error keeps the same error and world-token result. Measurement is pure;
it introduces no additional world-token transition or coefficient-counter advance.

The success theorems expose the actual initialized training equation, its chronology, its next
counter, and the successful measurement equation at that same final state. The rational result
is the existing Top-1 error rate of that checkpoint evaluation's predictions. These are
conditional consequences of the whole action returning, not assertions that training or
measurement succeeds.

Training data batches, test samples, the evaluation set and its association with those samples
remain supplied. Method coefficients are fixed. Initializer seeds in the configuration and the
coefficient seed/counter are distinct inputs. No loader, preprocessing, scheduling, dataset
provenance, native-runtime agreement or historical execution is established.
-/

namespace ModernClassifierTrainedMeasurement

open Spec TorchLean
open TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer
open ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch prepare)
open ModernClassifierMeasurement (ImageSample MeasurementFailure)

/-- The existing seeded sequence result, without a new state representation. -/
abbrev TrainedResult (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) : Type :=
  (List StepRecord × TrainingState cfg State) × SeedCounter

/-- Retain the training result even when its checkpoint measurement fails. -/
abbrev MeasuredResult (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) (n : Nat) : Type :=
  TrainedResult cfg State × Except (MeasurementFailure n) ℚ

/-- The designated classifier tensors and coupled-Adam optimizer initialization. -/
def adamStart (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) : TrainingState cfg (AdamFamily Binary32) where
  size := B
  positive := hB
  tensors := ModernClassifierInitialization.initialState B hB cfg
  optimizerStates := ModernClassifierInitialization.adamInitialStates B hB cfg setting

/-- The designated classifier tensors and AdamW optimizer initialization. -/
def adamWStart (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) : TrainingState cfg (AdamWFamily Binary32) where
  size := B
  positive := hB
  tensors := ModernClassifierInitialization.initialState B hB cfg
  optimizerStates := ModernClassifierInitialization.adamWInitialStates B hB cfg setting

/-- Initialize the tensor pack once and use it for both fields of the AdamW training state. -/
def adamWStartImpl (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) : TrainingState cfg (AdamWFamily Binary32) :=
  let tensors := ModernClassifierInitialization.initialState B hB cfg
  { size := B
    positive := hB
    tensors := tensors
    optimizerStates := initAdamW setting tensors }

/-- Sharing the initial tensor pack preserves the complete initial training state. -/
@[csimp] theorem adamWStart_csimp : @adamWStart = @adamWStartImpl := by
  funext B hB cfg setting
  rfl

/-- The designated classifier tensors and coupled-SGD momentum initialization. -/
def sgdStart (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) : TrainingState cfg Optim.MomentumSGD.State where
  size := B
  positive := hB
  tensors := ModernClassifierInitialization.initialState B hB cfg
  optimizerStates := ModernClassifierInitialization.sgdInitialStates B hB cfg β

/-- The designated classifier tensors and SGDW momentum initialization. -/
def sgdwStart (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (β : Binary32) : TrainingState cfg Optim.MomentumSGD.State where
  size := B
  positive := hB
  tensors := ModernClassifierInitialization.initialState B hB cfg
  optimizerStates := ModernClassifierInitialization.sgdwInitialStates B hB cfg β

/-- The existing complete test error at the returned state's own checkpoint and size. -/
def finalTestError {τ : Shape} {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (name : String) (batchSize : Nat) (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) (final : TrainingState cfg State) :
    Except (MeasurementFailure stream.size) ℚ :=
  ModernClassifierMeasurement.testError name batchSize stream evaluationSet cfg
    final.size final.positive final.tensors

/-- Successful measurement identifies the complete checkpoint evaluation and its Top-1 rate. -/
theorem finalTestError_ok {τ : Shape} {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {name : String} {batchSize : Nat} {stream : SampleStream (ImageSample τ)}
    {evaluationSet : AdamW.EvaluationSet stream.size 10} {final : TrainingState cfg State}
    {value : ℚ}
    (success : finalTestError name batchSize stream evaluationSet final = .ok value) :
    ∃ result : ModernTop1.Evaluation stream.size,
      ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
        final.size final.positive final.tensors = .ok result ∧
      value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  unfold finalTestError at success
  exact ModernClassifierMeasurement.testError_ok
    (τ := τ) (cfg := cfg) (sourceBatch := final.size) (sourcePositive := final.positive)
    (checkpoint := final.tensors) (name := name) (batchSize := batchSize) (stream := stream)
    (s := evaluationSet) success

section Adapter

variable {Result Failure Measurement : Type}

/-- Append a pure measurement only after the action has returned a successful result. -/
private def measureAfter (action : IO (Except Failure Result))
    (measure : Result → Measurement) : IO (Except Failure (Result × Measurement)) :=
  action >>= fun outcome => pure (match outcome with
    | .error failure => .error failure
    | .ok result => .ok (result, measure result))

private theorem measureAfter_world (action : IO (Except Failure Result))
    (measure : Result → Measurement) (s : Void IO.RealWorld) :
    measureAfter action measure s =
      match action s with
      | .error e s' => EST.Out.error e s'
      | .ok (.error failure) s' => EST.Out.ok (.error failure) s'
      | .ok (.ok result) s' => EST.Out.ok (.ok (result, measure result)) s' := by
  cases h : action s with
  | error e token => exact io_bind_error h
  | ok outcome token =>
      cases outcome with
      | error failure => exact io_bind_ok h
      | ok result => exact io_bind_ok h

private theorem measureAfter_ok_iff (action : IO (Except Failure Result))
    (measure : Result → Measurement) (s s' : Void IO.RealWorld)
    (result : Result) (measurement : Measurement) :
    measureAfter action measure s = EST.Out.ok (.ok (result, measurement)) s' ↔
      action s = EST.Out.ok (.ok result) s' ∧ measure result = measurement := by
  constructor
  · intro returned
    cases h : action s with
    | error e token =>
        rw [measureAfter_world, h] at returned
        cases returned
    | ok outcome token =>
        cases outcome with
        | error failure =>
            rw [measureAfter_world, h] at returned
            cases returned
        | ok actual =>
            rw [measureAfter_world, h] at returned
            injection returned with houtcome htoken
            have hpair : (actual, measure actual) = (result, measurement) :=
              Except.ok.inj houtcome
            have hresult : actual = result := congrArg Prod.fst hpair
            have hmeasurement : measure actual = measurement := congrArg Prod.snd hpair
            subst result
            subst s'
            exact ⟨rfl, hmeasurement⟩
  · rintro ⟨returned, measured⟩
    rw [measureAfter_world, returned]
    cases measured
    rfl

private theorem measureAfter_failure_iff (action : IO (Except Failure Result))
    (measure : Result → Measurement) (s s' : Void IO.RealWorld) (failure : Failure) :
    measureAfter action measure s = EST.Out.ok (.error failure) s' ↔
      action s = EST.Out.ok (.error failure) s' := by
  cases h : action s with
  | error e token => simp [measureAfter_world, h]
  | ok outcome token => cases outcome <;> simp [measureAfter_world, h]

private theorem measureAfter_throw_iff (action : IO (Except Failure Result))
    (measure : Result → Measurement) (s s' : Void IO.RealWorld) (e : IO.Error) :
    measureAfter action measure s = EST.Out.error e s' ↔
      action s = EST.Out.error e s' := by
  cases h : action s with
  | error error token => simp [measureAfter_world, h]
  | ok outcome token => cases outcome <;> simp [measureAfter_world, h]

end Adapter

/-- Initialize coupled Adam, run its concrete seeded sequence and measure its final checkpoint. -/
def adamTrainedMeasurement {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) :
    IO (Except (SequenceFailure BatchFailure) (MeasuredResult cfg (AdamFamily Binary32) stream.size)) :=
  measureAfter
    (ModernClassifierSeededSequence.adamSequence cfg lam
        (adamStart B hB cfg setting) g batches)
    (fun trained => finalTestError (cfg := cfg) (State := (AdamFamily Binary32))
      name batchSize stream evaluationSet trained.1.2)

/-- The returned measurement, including a failure, belongs to this returned training result. -/
theorem adamTrainedMeasurement_result_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamFamily Binary32))
    (measurement : Except (MeasurementFailure stream.size) ℚ) :
    adamTrainedMeasurement B hB cfg setting lam g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (trained, measurement)) s' ↔
      ModernClassifierSeededSequence.adamSequence cfg lam
        (adamStart B hB cfg setting) g batches s = EST.Out.ok (.ok trained) s' ∧
      finalTestError name batchSize stream evaluationSet trained.1.2 = measurement := by
  unfold adamTrainedMeasurement
  exact measureAfter_ok_iff _ _ s s' trained measurement

/-- An outer failure is exactly the original training failure, with the same token. -/
theorem adamTrainedMeasurement_training_failure_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (failure : SequenceFailure BatchFailure) :
    adamTrainedMeasurement B hB cfg setting lam g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.error failure) s' ↔
      ModernClassifierSeededSequence.adamSequence cfg lam
        (adamStart B hB cfg setting) g batches s = EST.Out.ok (.error failure) s' := by
  unfold adamTrainedMeasurement
  exact measureAfter_failure_iff _ _ s s' failure

/-- A thrown training error is propagated unchanged, with the same world-token result. -/
theorem adamTrainedMeasurement_throw_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamTrainedMeasurement B hB cfg setting lam g batches name batchSize stream evaluationSet s =
        EST.Out.error e s' ↔
      ModernClassifierSeededSequence.adamSequence cfg lam
        (adamStart B hB cfg setting) g batches s = EST.Out.error e s' := by
  unfold adamTrainedMeasurement
  exact measureAfter_throw_iff _ _ s s' e

/-- Whole-action success entails initialized training and the Top-1 rate of its final checkpoint. -/
theorem adamTrainedMeasurement_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter) (value : ℚ)
    (returned : adamTrainedMeasurement B hB cfg setting lam g batches name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok value)) s') :
    ModernClassifierSeededSequence.adamSequence cfg lam
        (adamStart B hB cfg setting) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) (adamStart B hB cfg setting)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok value ∧
      ∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  have actual := (adamTrainedMeasurement_result_iff B hB cfg setting lam g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok value)).1 returned
  have chronology := (ModernClassifierSeededSequence.adamSequence_ok_iff cfg lam
    (adamStart B hB cfg setting) g batches s s' records final next).1 actual.1
  exact ⟨actual.1, chronology.1, chronology.2, actual.2,
    finalTestError_ok (cfg := cfg) (State := (AdamFamily Binary32)) (final := final) actual.2⟩

/-- Initialize AdamW, run its concrete seeded sequence and measure its final checkpoint. -/
def adamWTrainedMeasurement {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) :
    IO (Except (SequenceFailure BatchFailure) (MeasuredResult cfg (AdamWFamily Binary32) stream.size)) :=
  measureAfter
    (ModernClassifierSeededSequence.adamWSequence cfg
        (adamWStart B hB cfg setting) g batches)
    (fun trained => finalTestError (cfg := cfg) (State := (AdamWFamily Binary32))
      name batchSize stream evaluationSet trained.1.2)

/-- The returned measurement, including a failure, belongs to this returned training result. -/
theorem adamWTrainedMeasurement_result_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamWFamily Binary32))
    (measurement : Except (MeasurementFailure stream.size) ℚ) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (trained, measurement)) s' ↔
      ModernClassifierSeededSequence.adamWSequence cfg
        (adamWStart B hB cfg setting) g batches s = EST.Out.ok (.ok trained) s' ∧
      finalTestError name batchSize stream evaluationSet trained.1.2 = measurement := by
  unfold adamWTrainedMeasurement
  exact measureAfter_ok_iff _ _ s s' trained measurement

/-- An outer failure is exactly the original training failure, with the same token. -/
theorem adamWTrainedMeasurement_training_failure_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (failure : SequenceFailure BatchFailure) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.error failure) s' ↔
      ModernClassifierSeededSequence.adamWSequence cfg
        (adamWStart B hB cfg setting) g batches s = EST.Out.ok (.error failure) s' := by
  unfold adamWTrainedMeasurement
  exact measureAfter_failure_iff _ _ s s' failure

/-- A thrown training error is propagated unchanged, with the same world-token result. -/
theorem adamWTrainedMeasurement_throw_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
        EST.Out.error e s' ↔
      ModernClassifierSeededSequence.adamWSequence cfg
        (adamWStart B hB cfg setting) g batches s = EST.Out.error e s' := by
  unfold adamWTrainedMeasurement
  exact measureAfter_throw_iff _ _ s s' e

/-- Whole-action success entails initialized training and the Top-1 rate of its final checkpoint. -/
theorem adamWTrainedMeasurement_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter) (value : ℚ)
    (returned : adamWTrainedMeasurement B hB cfg setting g batches name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok value)) s') :
    ModernClassifierSeededSequence.adamWSequence cfg
        (adamWStart B hB cfg setting) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) (adamWStart B hB cfg setting)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok value ∧
      ∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  have actual := (adamWTrainedMeasurement_result_iff B hB cfg setting g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok value)).1 returned
  have chronology := (ModernClassifierSeededSequence.adamWSequence_ok_iff cfg
    (adamWStart B hB cfg setting) g batches s s' records final next).1 actual.1
  exact ⟨actual.1, chronology.1, chronology.2, actual.2,
    finalTestError_ok (cfg := cfg) (State := (AdamWFamily Binary32)) (final := final) actual.2⟩

/-- Initialize coupled SGD, run its concrete seeded sequence and measure its final checkpoint. -/
def sgdTrainedMeasurement {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) :
    IO (Except (SequenceFailure BatchFailure) (MeasuredResult cfg Optim.MomentumSGD.State stream.size)) :=
  measureAfter
    (ModernClassifierSeededSequence.sgdSequence cfg α lam η
        (sgdStart B hB cfg β) g batches)
    (fun trained => finalTestError (cfg := cfg) (State := Optim.MomentumSGD.State)
      name batchSize stream evaluationSet trained.1.2)

/-- The returned measurement, including a failure, belongs to this returned training result. -/
theorem sgdTrainedMeasurement_result_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure stream.size) ℚ) :
    sgdTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (trained, measurement)) s' ↔
      ModernClassifierSeededSequence.sgdSequence cfg α lam η
        (sgdStart B hB cfg β) g batches s = EST.Out.ok (.ok trained) s' ∧
      finalTestError name batchSize stream evaluationSet trained.1.2 = measurement := by
  unfold sgdTrainedMeasurement
  exact measureAfter_ok_iff _ _ s s' trained measurement

/-- An outer failure is exactly the original training failure, with the same token. -/
theorem sgdTrainedMeasurement_training_failure_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (failure : SequenceFailure BatchFailure) :
    sgdTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.error failure) s' ↔
      ModernClassifierSeededSequence.sgdSequence cfg α lam η
        (sgdStart B hB cfg β) g batches s = EST.Out.ok (.error failure) s' := by
  unfold sgdTrainedMeasurement
  exact measureAfter_failure_iff _ _ s s' failure

/-- A thrown training error is propagated unchanged, with the same world-token result. -/
theorem sgdTrainedMeasurement_throw_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.error e s' ↔
      ModernClassifierSeededSequence.sgdSequence cfg α lam η
        (sgdStart B hB cfg β) g batches s = EST.Out.error e s' := by
  unfold sgdTrainedMeasurement
  exact measureAfter_throw_iff _ _ s s' e

/-- Whole-action success entails initialized training and the Top-1 rate of its final checkpoint. -/
theorem sgdTrainedMeasurement_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) (value : ℚ)
    (returned : sgdTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok value)) s') :
    ModernClassifierSeededSequence.sgdSequence cfg α lam η
        (sgdStart B hB cfg β) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) (sgdStart B hB cfg β)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok value ∧
      ∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  have actual := (sgdTrainedMeasurement_result_iff B hB cfg α lam η β g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok value)).1 returned
  have chronology := (ModernClassifierSeededSequence.sgdSequence_ok_iff cfg α lam η
    (sgdStart B hB cfg β) g batches s s' records final next).1 actual.1
  exact ⟨actual.1, chronology.1, chronology.2, actual.2,
    finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) actual.2⟩

/-- Initialize SGDW, run its concrete seeded sequence and measure its final checkpoint. -/
def sgdwTrainedMeasurement {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10) :
    IO (Except (SequenceFailure BatchFailure) (MeasuredResult cfg Optim.MomentumSGD.State stream.size)) :=
  measureAfter
    (ModernClassifierSeededSequence.sgdwSequence cfg α lam η
        (sgdwStart B hB cfg β) g batches)
    (fun trained => finalTestError (cfg := cfg) (State := Optim.MomentumSGD.State)
      name batchSize stream evaluationSet trained.1.2)

/-- The returned measurement, including a failure, belongs to this returned training result. -/
theorem sgdwTrainedMeasurement_result_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure stream.size) ℚ) :
    sgdwTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.ok (trained, measurement)) s' ↔
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η
        (sgdwStart B hB cfg β) g batches s = EST.Out.ok (.ok trained) s' ∧
      finalTestError name batchSize stream evaluationSet trained.1.2 = measurement := by
  unfold sgdwTrainedMeasurement
  exact measureAfter_ok_iff _ _ s s' trained measurement

/-- An outer failure is exactly the original training failure, with the same token. -/
theorem sgdwTrainedMeasurement_training_failure_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (failure : SequenceFailure BatchFailure) :
    sgdwTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.ok (.error failure) s' ↔
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η
        (sgdwStart B hB cfg β) g batches s = EST.Out.ok (.error failure) s' := by
  unfold sgdwTrainedMeasurement
  exact measureAfter_failure_iff _ _ s s' failure

/-- A thrown training error is propagated unchanged, with the same world-token result. -/
theorem sgdwTrainedMeasurement_throw_iff {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdwTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
        EST.Out.error e s' ↔
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η
        (sgdwStart B hB cfg β) g batches s = EST.Out.error e s' := by
  unfold sgdwTrainedMeasurement
  exact measureAfter_throw_iff _ _ s s' e

/-- Whole-action success entails initialized training and the Top-1 rate of its final checkpoint. -/
theorem sgdwTrainedMeasurement_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (batches : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) (value : ℚ)
    (returned : sgdwTrainedMeasurement B hB cfg α lam η β g batches name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok value)) s') :
    ModernClassifierSeededSequence.sgdwSequence cfg α lam η
        (sgdwStart B hB cfg β) g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) (sgdwStart B hB cfg β)
        (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok value ∧
      ∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        value = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction := by
  have actual := (sgdwTrainedMeasurement_result_iff B hB cfg α lam η β g batches
    name batchSize stream evaluationSet s s' ((records, final), next) (.ok value)).1 returned
  have chronology := (ModernClassifierSeededSequence.sgdwSequence_ok_iff cfg α lam η
    (sgdwStart B hB cfg β) g batches s s' records final next).1 actual.1
  exact ⟨actual.1, chronology.1, chronology.2, actual.2,
    finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) actual.2⟩

end ModernClassifierTrainedMeasurement
