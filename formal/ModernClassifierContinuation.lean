import ModernClassifierExperiment

/-!
# Continuation from a returned classifier state

The four methods prepare the supplied labelled dataset, run the existing seeded
sequence from the supplied tensors, optimizer states and coefficient counter, and
retain checkpoint test error and segment-local trajectory loss independently.
They do not initialize, choose a schedule, or accumulate earlier records.

Rate replacement changes only stored Adam or AdamW rates. All values remain
binary32 values with the existing operation conventions. This module does not
identify a supplied pass with a paper epoch, assert runtime execution, or choose
a policy for continuing after an inner measurement failure.
-/

namespace ModernClassifierContinuation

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
open ModernClassifierExperiment (Failure Result generated_pass)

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

section Composition

variable {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}

/-- Private composition only; all public callers fix an actual seeded action. -/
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


section Continuation

variable {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

/-- Private composition; the public methods fix the actual seeded sequence. -/
private def resume
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (TrainedResult cfg State)))
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg State test.size)) :=
  execute (trainingBatches train trainName trainBatchSize)
    (fun batches => measureAfter (action batches)
      (fun trained => finalTestError (cfg := cfg) (State := State)
        testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) trained.1.2))

private theorem resume_result_iff
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (TrainedResult cfg State)))
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg State)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    resume action train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.ok (.ok ((trained, measurement), trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        action batches s = EST.Out.ok (.ok trained) s' ∧
        finalTestError testName testBatchSize (stream test)
          (evaluationSet test testNonempty testUnique) trained.1.2 = measurement ∧
        trajectoryLoss trained.1.1 = trajectory := by
  let measure : TrainedResult cfg State → Except (MeasurementFailure test.size) ℚ :=
    fun actual => finalTestError (cfg := cfg) (State := State)
      testName testBatchSize (stream test)
      (evaluationSet test testNonempty testUnique) actual.1.2
  simp only [resume, execute_result_iff]
  constructor
  · rintro ⟨batches, prepared, returned, loss⟩
    obtain ⟨trainedReturned, measured⟩ :=
      (measureAfter_ok_iff (action batches) measure s s' trained measurement).mp returned
    exact ⟨batches, prepared, trainedReturned, measured, loss⟩
  · rintro ⟨batches, prepared, returned, measured, loss⟩
    exact ⟨batches, prepared,
      (measureAfter_ok_iff (action batches) measure s s' trained measurement).mpr
        ⟨returned, measured⟩, loss⟩

private theorem resume_preparation_failure_iff
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (TrainedResult cfg State)))
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    resume action train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  simp only [resume, execute_preparation_failure_iff]

private theorem resume_training_failure_iff
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (TrainedResult cfg State)))
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    resume action train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        action batches s = EST.Out.ok (.error failure) s' := by
  let measure : TrainedResult cfg State → Except (MeasurementFailure test.size) ℚ :=
    fun actual => finalTestError (cfg := cfg) (State := State)
      testName testBatchSize (stream test)
      (evaluationSet test testNonempty testUnique) actual.1.2
  simp only [resume, execute_training_failure_iff]
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (measureAfter_failure_iff (action batches) measure s s' failure).mp returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (measureAfter_failure_iff (action batches) measure s s' failure).mpr returned⟩

private theorem resume_throw_iff
    (action : List DataBatch → IO
      (Except (SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
        (TrainedResult cfg State)))
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    resume action train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        action batches s = EST.Out.error e s' := by
  let measure : TrainedResult cfg State → Except (MeasurementFailure test.size) ℚ :=
    fun actual => finalTestError (cfg := cfg) (State := State)
      testName testBatchSize (stream test)
      (evaluationSet test testNonempty testUnique) actual.1.2
  simp only [resume, execute_throw_iff]
  constructor
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (measureAfter_throw_iff (action batches) measure s s' e).mp returned⟩
  · rintro ⟨batches, prepared, returned⟩
    exact ⟨batches, prepared,
      (measureAfter_throw_iff (action batches) measure s s' e).mpr returned⟩

end Continuation

/-- Replace only the Adam rate in the supplied training state. -/
def adamSetRate {cfg : ModernShakeClassifier.ClassifierConfig} (lr : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) :
    TrainingState cfg (AdamFamily Binary32) :=
  { start with optimizerStates := setAdamRate lr start.optimizerStates }

/-- Replace only the AdamW rate, retaining decay as well as all optimizer history. -/
def adamWSetRate {cfg : ModernShakeClassifier.ClassifierConfig} (lr : Binary32)
    (start : TrainingState cfg (AdamWFamily Binary32)) :
    TrainingState cfg (AdamWFamily Binary32) :=
  { start with optimizerStates := setAdamWRate lr start.optimizerStates }

/-- Continue adam from the supplied state and coefficient counter, without initialization. -/
def adam (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg (AdamFamily Binary32) test.size)) :=
  resume (ModernClassifierSeededSequence.adamSequence cfg lam start g)
    train test trainName trainBatchSize testName testBatchSize testNonempty testUnique

/-- Continue adamW from the supplied state and coefficient counter, without initialization. -/
def adamW (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg (AdamWFamily Binary32) test.size)) :=
  resume (ModernClassifierSeededSequence.adamWSequence cfg start g)
    train test trainName trainBatchSize testName testBatchSize testNonempty testUnique

/-- Continue sgd from the supplied state and coefficient counter, without initialization. -/
def sgd (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg Optim.MomentumSGD.State test.size)) :=
  resume (ModernClassifierSeededSequence.sgdSequence cfg α lam η start g)
    train test trainName trainBatchSize testName testBatchSize testNonempty testUnique

/-- Continue sgdw from the supplied state and coefficient counter, without initialization. -/
def sgdw (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (Except Failure (Result cfg Optim.MomentumSGD.State test.size)) :=
  resume (ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g)
    train test trainName trainBatchSize testName testBatchSize testNonempty testUnique

/-- Rate replacement keeps the dependent classifier state index and tensors fixed. -/
theorem adamSetRate_state {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamFamily Binary32)) :
    (adamSetRate lr start).size = start.size ∧
      (adamSetRate lr start).positive = start.positive ∧
      (adamSetRate lr start).tensors = start.tensors ∧
      (adamSetRate lr start).optimizerStates = setAdamRate lr start.optimizerStates :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every stored field except rate is retained at every optimizer position. -/
theorem adamSetRate_fields {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamFamily Binary32))
    (i : Fin (ModernShakeClassifier.classifierShapes start.size start.positive cfg).length) :
    (stateAt (adamSetRate lr start).optimizerStates i).learningRate = lr ∧
      (stateAt (adamSetRate lr start).optimizerStates i).beta1 =
        (stateAt start.optimizerStates i).beta1 ∧
      (stateAt (adamSetRate lr start).optimizerStates i).beta2 =
        (stateAt start.optimizerStates i).beta2 ∧
      (stateAt (adamSetRate lr start).optimizerStates i).epsilon =
        (stateAt start.optimizerStates i).epsilon ∧
      (stateAt (adamSetRate lr start).optimizerStates i).firstMoment =
        (stateAt start.optimizerStates i).firstMoment ∧
      (stateAt (adamSetRate lr start).optimizerStates i).secondMoment =
        (stateAt start.optimizerStates i).secondMoment ∧
      (stateAt (adamSetRate lr start).optimizerStates i).stepCount =
        (stateAt start.optimizerStates i).stepCount ∧
      (stateAt (adamSetRate lr start).optimizerStates i).powers.first =
        (stateAt start.optimizerStates i).powers.first ∧
      (stateAt (adamSetRate lr start).optimizerStates i).powers.second =
        (stateAt start.optimizerStates i).powers.second :=
  setAdamRate_at lr start.optimizerStates i

/-- Restoring the old rate recovers the entire optimizer record, including certified powers. -/
theorem adamSetRate_restore_at {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamFamily Binary32))
    (i : Fin (ModernShakeClassifier.classifierShapes start.size start.positive cfg).length) :
    withAdamRate (stateAt start.optimizerStates i).learningRate
      (stateAt (adamSetRate lr start).optimizerStates i) =
        stateAt start.optimizerStates i := by
  change withAdamRate (stateAt start.optimizerStates i).learningRate
    (stateAt (setAdamRate lr start.optimizerStates) i) = stateAt start.optimizerStates i
  rewrite [stateAt_setAdamRate]
  exact withAdamRate_restore lr (stateAt start.optimizerStates i)

/-- Rate replacement keeps the dependent classifier state index and tensors fixed. -/
theorem adamWSetRate_state {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamWFamily Binary32)) :
    (adamWSetRate lr start).size = start.size ∧
      (adamWSetRate lr start).positive = start.positive ∧
      (adamWSetRate lr start).tensors = start.tensors ∧
      (adamWSetRate lr start).optimizerStates = setAdamWRate lr start.optimizerStates :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Every stored field except rate is retained at every optimizer position. -/
theorem adamWSetRate_fields {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamWFamily Binary32))
    (i : Fin (ModernShakeClassifier.classifierShapes start.size start.positive cfg).length) :
    (stateAt (adamWSetRate lr start).optimizerStates i).learningRate = lr ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).weightDecay =
        (stateAt start.optimizerStates i).weightDecay ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).beta1 =
        (stateAt start.optimizerStates i).beta1 ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).beta2 =
        (stateAt start.optimizerStates i).beta2 ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).epsilon =
        (stateAt start.optimizerStates i).epsilon ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).firstMoment =
        (stateAt start.optimizerStates i).firstMoment ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).secondMoment =
        (stateAt start.optimizerStates i).secondMoment ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).stepCount =
        (stateAt start.optimizerStates i).stepCount ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).powers.first =
        (stateAt start.optimizerStates i).powers.first ∧
      (stateAt (adamWSetRate lr start).optimizerStates i).powers.second =
        (stateAt start.optimizerStates i).powers.second :=
  setAdamWRate_at lr start.optimizerStates i

/-- Restoring the old rate recovers the entire optimizer record, including certified powers. -/
theorem adamWSetRate_restore_at {cfg : ModernShakeClassifier.ClassifierConfig}
    (lr : Binary32) (start : TrainingState cfg (AdamWFamily Binary32))
    (i : Fin (ModernShakeClassifier.classifierShapes start.size start.positive cfg).length) :
    withAdamWRate (stateAt start.optimizerStates i).learningRate
      (stateAt (adamWSetRate lr start).optimizerStates i) =
        stateAt start.optimizerStates i := by
  change withAdamWRate (stateAt start.optimizerStates i).learningRate
    (stateAt (setAdamWRate lr start.optimizerStates) i) = stateAt start.optimizerStates i
  rewrite [stateAt_setAdamWRate]
  exact withAdamWRate_restore lr (stateAt start.optimizerStates i)

/-- Exact success, including independently failed inner measurements. -/
theorem adam_result_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamFamily Binary32))
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((trained, measurement), trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamSequence cfg lam start g batches s = EST.Out.ok (.ok trained) s' ∧
        finalTestError testName testBatchSize (stream test)
          (evaluationSet test testNonempty testUnique) trained.1.2 = measurement ∧
        trajectoryLoss trained.1.1 = trajectory := by
  exact resume_result_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (ModernClassifierSeededSequence.adamSequence cfg lam start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' trained measurement trajectory

/-- Preparation precedes all training and preserves the original world token. -/
theorem adam_preparation_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  exact resume_preparation_failure_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (ModernClassifierSeededSequence.adamSequence cfg lam start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- An indexed training failure and its returned world token are retained verbatim. -/
theorem adam_training_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamSequence cfg lam start g batches s = EST.Out.ok (.error failure) s' := by
  exact resume_training_failure_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (ModernClassifierSeededSequence.adamSequence cfg lam start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- A thrown IO error retains both its error value and world token. -/
theorem adam_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamSequence cfg lam start g batches s = EST.Out.error e s' := by
  exact resume_throw_iff (cfg := cfg) (State := (AdamFamily Binary32))
    (ModernClassifierSeededSequence.adamSequence cfg lam start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' e

/-- Whole-return consequences from the supplied state, without reinitialization. -/
theorem adam_success (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.adamSequence cfg lam start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) start (prepare g batches)
        s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      (prepare g batches).map ModernClassifierSeededSequence.batchData = batches ∧
      records.length = batches.length ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      next.seed = g.seed ∧ next.counter = g.counter + 24 * records.length ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (adam_result_iff cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' ((records, final), next) measurement trajectory).1 returned
  have chronological := (ModernClassifierSeededSequence.adamSequence_ok_iff
    cfg lam start g batches s s' records final next).1 actual
  obtain ⟨lengths, sizes, counterRecords, seed, counter⟩ :=
    ModernClassifierSeededSequence.prepared_chronology_result
      chronological.1 chronological.2
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual, chronological.1, chronological.2,
    ModernClassifierSeededSequence.prepare_data g batches,
    lengths, sizes, count, seed, counter, measured, loss⟩

/-- Both successful measured meanings refer to this segment and its returned checkpoint. -/
theorem adam_measurements (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adam cfg lam start g train test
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
  obtain ⟨batches, prepared, actual, chronological, nextEq, dataEq, lengths,
    sizes, count, seed, counter, measured, loss⟩ :=
    adam_success cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := (AdamFamily Binary32)) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Exact success, including independently failed inner measurements. -/
theorem adamW_result_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamWFamily Binary32))
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((trained, measurement), trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamWSequence cfg start g batches s = EST.Out.ok (.ok trained) s' ∧
        finalTestError testName testBatchSize (stream test)
          (evaluationSet test testNonempty testUnique) trained.1.2 = measurement ∧
        trajectoryLoss trained.1.1 = trajectory := by
  exact resume_result_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (ModernClassifierSeededSequence.adamWSequence cfg start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' trained measurement trajectory

/-- Preparation precedes all training and preserves the original world token. -/
theorem adamW_preparation_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  exact resume_preparation_failure_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (ModernClassifierSeededSequence.adamWSequence cfg start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- An indexed training failure and its returned world token are retained verbatim. -/
theorem adamW_training_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamWSequence cfg start g batches s = EST.Out.ok (.error failure) s' := by
  exact resume_training_failure_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (ModernClassifierSeededSequence.adamWSequence cfg start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- A thrown IO error retains both its error value and world token. -/
theorem adamW_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.adamWSequence cfg start g batches s = EST.Out.error e s' := by
  exact resume_throw_iff (cfg := cfg) (State := (AdamWFamily Binary32))
    (ModernClassifierSeededSequence.adamWSequence cfg start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' e

/-- Whole-return consequences from the supplied state, without reinitialization. -/
theorem adamW_success (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.adamWSequence cfg start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) start (prepare g batches)
        s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      (prepare g batches).map ModernClassifierSeededSequence.batchData = batches ∧
      records.length = batches.length ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      next.seed = g.seed ∧ next.counter = g.counter + 24 * records.length ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (adamW_result_iff cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' ((records, final), next) measurement trajectory).1 returned
  have chronological := (ModernClassifierSeededSequence.adamWSequence_ok_iff
    cfg start g batches s s' records final next).1 actual
  obtain ⟨lengths, sizes, counterRecords, seed, counter⟩ :=
    ModernClassifierSeededSequence.prepared_chronology_result
      chronological.1 chronological.2
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual, chronological.1, chronological.2,
    ModernClassifierSeededSequence.prepare_data g batches,
    lengths, sizes, count, seed, counter, measured, loss⟩

/-- Both successful measured meanings refer to this segment and its returned checkpoint. -/
theorem adamW_measurements (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adamW cfg start g train test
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
  obtain ⟨batches, prepared, actual, chronological, nextEq, dataEq, lengths,
    sizes, count, seed, counter, measured, loss⟩ :=
    adamW_success cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := (AdamWFamily Binary32)) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Exact success, including independently failed inner measurements. -/
theorem sgd_result_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((trained, measurement), trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdSequence cfg α lam η start g batches s = EST.Out.ok (.ok trained) s' ∧
        finalTestError testName testBatchSize (stream test)
          (evaluationSet test testNonempty testUnique) trained.1.2 = measurement ∧
        trajectoryLoss trained.1.1 = trajectory := by
  exact resume_result_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' trained measurement trajectory

/-- Preparation precedes all training and preserves the original world token. -/
theorem sgd_preparation_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  exact resume_preparation_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- An indexed training failure and its returned world token are retained verbatim. -/
theorem sgd_training_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdSequence cfg α lam η start g batches s = EST.Out.ok (.error failure) s' := by
  exact resume_training_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- A thrown IO error retains both its error value and world token. -/
theorem sgd_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdSequence cfg α lam η start g batches s = EST.Out.error e s' := by
  exact resume_throw_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' e

/-- Whole-return consequences from the supplied state, without reinitialization. -/
theorem sgd_success (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.sgdSequence cfg α lam η start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) start (prepare g batches)
        s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      (prepare g batches).map ModernClassifierSeededSequence.batchData = batches ∧
      records.length = batches.length ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      next.seed = g.seed ∧ next.counter = g.counter + 24 * records.length ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (sgd_result_iff cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' ((records, final), next) measurement trajectory).1 returned
  have chronological := (ModernClassifierSeededSequence.sgdSequence_ok_iff
    cfg α lam η start g batches s s' records final next).1 actual
  obtain ⟨lengths, sizes, counterRecords, seed, counter⟩ :=
    ModernClassifierSeededSequence.prepared_chronology_result
      chronological.1 chronological.2
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual, chronological.1, chronological.2,
    ModernClassifierSeededSequence.prepare_data g batches,
    lengths, sizes, count, seed, counter, measured, loss⟩

/-- Both successful measured meanings refer to this segment and its returned checkpoint. -/
theorem sgd_measurements (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgd cfg α lam η start g train test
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
  obtain ⟨batches, prepared, actual, chronological, nextEq, dataEq, lengths,
    sizes, count, seed, counter, measured, loss⟩ :=
    sgd_success cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Exact success, including independently failed inner measurements. -/
theorem sgdw_result_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ)) :
    sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.ok ((trained, measurement), trajectory)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g batches s = EST.Out.ok (.ok trained) s' ∧
        finalTestError testName testBatchSize (stream test)
          (evaluationSet test testNonempty testUnique) trained.1.2 = measurement ∧
        trajectoryLoss trained.1.1 = trajectory := by
  exact resume_result_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' trained measurement trajectory

/-- Preparation precedes all training and preserves the original world token. -/
theorem sgdw_preparation_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (failure : ModernClassifierLabelledData.BatchFailure) :
    sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation failure)) s' ↔
      trainingBatches train trainName trainBatchSize = .error failure ∧ s = s' := by
  exact resume_preparation_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- An indexed training failure and its returned world token are retained verbatim. -/
theorem sgdw_training_failure_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure) :
    sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.training failure)) s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g batches s = EST.Out.ok (.error failure) s' := by
  exact resume_training_failure_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure

/-- A thrown IO error retains both its error value and world token. -/
theorem sgdw_throw_iff (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error e s' ↔
      ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
        ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g batches s = EST.Out.error e s' := by
  exact resume_throw_iff (cfg := cfg) (State := Optim.MomentumSGD.State)
    (ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g) train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' e

/-- Whole-return consequences from the supplied state, without reinitialization. -/
theorem sgdw_success (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η start g batches s = EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) start (prepare g batches)
        s records final s' ∧
      next = Nat.iterate advance batches.length g ∧
      (prepare g batches).map ModernClassifierSeededSequence.batchData = batches ∧
      records.length = batches.length ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      next.seed = g.seed ∧ next.counter = g.counter + 24 * records.length ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement ∧
      trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (sgdw_result_iff cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' ((records, final), next) measurement trajectory).1 returned
  have chronological := (ModernClassifierSeededSequence.sgdwSequence_ok_iff
    cfg α lam η start g batches s s' records final next).1 actual
  obtain ⟨lengths, sizes, counterRecords, seed, counter⟩ :=
    ModernClassifierSeededSequence.prepared_chronology_result
      chronological.1 chronological.2
  have count : (records.map StepRecord.size).sum = train.size := by
    rw [sizes]
    exact (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
  exact ⟨batches, prepared, actual, chronological.1, chronological.2,
    ModernClassifierSeededSequence.prepare_data g batches,
    lengths, sizes, count, seed, counter, measured, loss⟩

/-- Both successful measured meanings refer to this segment and its returned checkpoint. -/
theorem sgdw_measurements (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgdw cfg α lam η start g train test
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
  obtain ⟨batches, prepared, actual, chronological, nextEq, dataEq, lengths,
    sizes, count, seed, counter, measured, loss⟩ :=
    sgdw_success cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique
      s s' records final next (.ok testError) (.ok (decoded, mean)) returned
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨finalTestError_ok (cfg := cfg) (State := Optim.MomentumSGD.State) (final := final) measured,
    meaning, meaning.denominator.trans count⟩

/-- Every generated sample and row comes from the complete supplied dataset. -/
theorem adam_generated_pass (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamFamily Binary32))
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((trained, measurement), trajectory)) s') :
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches train trainName trainBatchSize = .ok batches ∧
      trainingPass train trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data train) = batches ∧
      (retained.map TrainingBatch.entries).toArray.flatten =
        Array.ofFn (fun position : Fin train.size =>
          (position, ModernClassifierLabelledData.sample (train.entry position))) ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length)
        (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          (retained[index].data train).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data train).images row =
            ModernClassifierMeasurement.classifierImage (train.entry original).image := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (adam_result_iff cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' trained measurement trajectory).1 returned
  obtain ⟨retained, pass, same, covered, positions, labels, count, total, rows⟩ :=
    generated_pass prepared
  exact ⟨batches, retained, prepared, pass, same, covered, positions, labels, count, total, rows⟩

/-- The original initialized caller is exactly continuation at its actual start state. -/
theorem adam_initial_eq (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    ModernClassifierExperiment.adam B hB cfg setting lam g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique =
    adam cfg lam (adamStart B hB cfg setting) g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique := rfl

/-- Two conditional whole returns: the second segment starts from the first returned
state and counter, even if the first inner test or trajectory measurement failed.
The second trajectory contains only its own records. No failure policy is imposed. -/
theorem adam_initialized_then_continue (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (train₁ train₂ test : Dataset)
    (trainName₁ trainName₂ : String) (batchSize₁ batchSize₂ : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s₀ s₁ s₂ : Void IO.RealWorld) (records₁ records₂ : List StepRecord)
    (middle final : TrainingState cfg (AdamFamily Binary32)) (middleCounter next : SeedCounter)
    (measurement₁ measurement₂ : Except (MeasurementFailure test.size) ℚ)
    (trajectory₁ trajectory₂ : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (first : ModernClassifierExperiment.adam B hB cfg setting lam g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique s₀ =
        EST.Out.ok (.ok ((((records₁, middle), middleCounter), measurement₁), trajectory₁)) s₁)
    (second : adam cfg lam middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique s₁ =
        EST.Out.ok (.ok ((((records₂, final), next), measurement₂), trajectory₂)) s₂) :
    ∃ batches₁ batches₂,
      trainingBatches train₁ trainName₁ batchSize₁ = .ok batches₁ ∧
      trainingBatches train₂ trainName₂ batchSize₂ = .ok batches₂ ∧
      Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) (adamStart B hB cfg setting)
        (prepare g batches₁) s₀ records₁ middle s₁ ∧
      Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) middle
        (prepare middleCounter batches₂) s₁ records₂ final s₂ ∧
      middleCounter = Nat.iterate advance batches₁.length g ∧
      next = Nat.iterate advance batches₂.length middleCounter ∧
      (withTrajectory (cfg := cfg) (State := (AdamFamily Binary32))
        (((records₁, middle), middleCounter),
          finalTestError testName testBatchSize (stream test)
            (evaluationSet test testNonempty testUnique) middle)).1.1 =
          ((records₁, middle), middleCounter) ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) middle = measurement₁ ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement₂ ∧
      trajectoryLoss records₁ = trajectory₁ ∧ trajectoryLoss records₂ = trajectory₂ ∧
      (records₂.map StepRecord.size).sum = train₂.size ∧
      next.seed = g.seed ∧
      next.counter = g.counter + 24 * (records₁.length + records₂.length) := by
  have firstContinued := first
  rw [adam_initial_eq] at firstContinued
  obtain ⟨batches₁, prepared₁, actual₁, chronology₁, counter₁, data₁, lengths₁,
    sizes₁, count₁, seed₁, advance₁, measured₁, loss₁⟩ :=
    adam_success cfg lam (adamStart B hB cfg setting) g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique
      s₀ s₁ records₁ middle middleCounter measurement₁ trajectory₁ firstContinued
  obtain ⟨batches₂, prepared₂, actual₂, chronology₂, counter₂, data₂, lengths₂,
    sizes₂, count₂, seed₂, advance₂, measured₂, loss₂⟩ :=
    adam_success cfg lam middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique
      s₁ s₂ records₂ final next measurement₂ trajectory₂ second
  refine ⟨batches₁, batches₂, prepared₁, prepared₂, chronology₁, chronology₂,
    counter₁, counter₂, rfl, measured₁, measured₂, loss₁, loss₂, count₂,
    seed₂.trans seed₁, ?_⟩
  omega

/-- Every generated sample and row comes from the complete supplied dataset. -/
theorem adamW_generated_pass (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg (AdamWFamily Binary32))
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((trained, measurement), trajectory)) s') :
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches train trainName trainBatchSize = .ok batches ∧
      trainingPass train trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data train) = batches ∧
      (retained.map TrainingBatch.entries).toArray.flatten =
        Array.ofFn (fun position : Fin train.size =>
          (position, ModernClassifierLabelledData.sample (train.entry position))) ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length)
        (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          (retained[index].data train).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data train).images row =
            ModernClassifierMeasurement.classifierImage (train.entry original).image := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (adamW_result_iff cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' trained measurement trajectory).1 returned
  obtain ⟨retained, pass, same, covered, positions, labels, count, total, rows⟩ :=
    generated_pass prepared
  exact ⟨batches, retained, prepared, pass, same, covered, positions, labels, count, total, rows⟩

/-- The original initialized caller is exactly continuation at its actual start state. -/
theorem adamW_initial_eq (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    ModernClassifierExperiment.adamW B hB cfg setting g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique =
    adamW cfg (adamWStart B hB cfg setting) g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique := rfl

/-- Two conditional whole returns: the second segment starts from the first returned
state and counter, even if the first inner test or trajectory measurement failed.
The second trajectory contains only its own records. No failure policy is imposed. -/
theorem adamW_initialized_then_continue (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (train₁ train₂ test : Dataset)
    (trainName₁ trainName₂ : String) (batchSize₁ batchSize₂ : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s₀ s₁ s₂ : Void IO.RealWorld) (records₁ records₂ : List StepRecord)
    (middle final : TrainingState cfg (AdamWFamily Binary32)) (middleCounter next : SeedCounter)
    (measurement₁ measurement₂ : Except (MeasurementFailure test.size) ℚ)
    (trajectory₁ trajectory₂ : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (first : ModernClassifierExperiment.adamW B hB cfg setting g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique s₀ =
        EST.Out.ok (.ok ((((records₁, middle), middleCounter), measurement₁), trajectory₁)) s₁)
    (second : adamW cfg middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique s₁ =
        EST.Out.ok (.ok ((((records₂, final), next), measurement₂), trajectory₂)) s₂) :
    ∃ batches₁ batches₂,
      trainingBatches train₁ trainName₁ batchSize₁ = .ok batches₁ ∧
      trainingBatches train₂ trainName₂ batchSize₂ = .ok batches₂ ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) (adamWStart B hB cfg setting)
        (prepare g batches₁) s₀ records₁ middle s₁ ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) middle
        (prepare middleCounter batches₂) s₁ records₂ final s₂ ∧
      middleCounter = Nat.iterate advance batches₁.length g ∧
      next = Nat.iterate advance batches₂.length middleCounter ∧
      (withTrajectory (cfg := cfg) (State := (AdamWFamily Binary32))
        (((records₁, middle), middleCounter),
          finalTestError testName testBatchSize (stream test)
            (evaluationSet test testNonempty testUnique) middle)).1.1 =
          ((records₁, middle), middleCounter) ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) middle = measurement₁ ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement₂ ∧
      trajectoryLoss records₁ = trajectory₁ ∧ trajectoryLoss records₂ = trajectory₂ ∧
      (records₂.map StepRecord.size).sum = train₂.size ∧
      next.seed = g.seed ∧
      next.counter = g.counter + 24 * (records₁.length + records₂.length) := by
  have firstContinued := first
  rw [adamW_initial_eq] at firstContinued
  obtain ⟨batches₁, prepared₁, actual₁, chronology₁, counter₁, data₁, lengths₁,
    sizes₁, count₁, seed₁, advance₁, measured₁, loss₁⟩ :=
    adamW_success cfg (adamWStart B hB cfg setting) g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique
      s₀ s₁ records₁ middle middleCounter measurement₁ trajectory₁ firstContinued
  obtain ⟨batches₂, prepared₂, actual₂, chronology₂, counter₂, data₂, lengths₂,
    sizes₂, count₂, seed₂, advance₂, measured₂, loss₂⟩ :=
    adamW_success cfg middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique
      s₁ s₂ records₂ final next measurement₂ trajectory₂ second
  refine ⟨batches₁, batches₂, prepared₁, prepared₂, chronology₁, chronology₂,
    counter₁, counter₂, rfl, measured₁, measured₂, loss₁, loss₂, count₂,
    seed₂.trans seed₁, ?_⟩
  omega

/-- Every generated sample and row comes from the complete supplied dataset. -/
theorem sgd_generated_pass (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((trained, measurement), trajectory)) s') :
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches train trainName trainBatchSize = .ok batches ∧
      trainingPass train trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data train) = batches ∧
      (retained.map TrainingBatch.entries).toArray.flatten =
        Array.ofFn (fun position : Fin train.size =>
          (position, ModernClassifierLabelledData.sample (train.entry position))) ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length)
        (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          (retained[index].data train).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data train).images row =
            ModernClassifierMeasurement.classifierImage (train.entry original).image := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (sgd_result_iff cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' trained measurement trajectory).1 returned
  obtain ⟨retained, pass, same, covered, positions, labels, count, total, rows⟩ :=
    generated_pass prepared
  exact ⟨batches, retained, prepared, pass, same, covered, positions, labels, count, total, rows⟩

/-- The original initialized caller is exactly continuation at its actual start state. -/
theorem sgd_initial_eq (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    ModernClassifierExperiment.sgd B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique =
    sgd cfg α lam η (sgdStart B hB cfg β) g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique := rfl

/-- Two conditional whole returns: the second segment starts from the first returned
state and counter, even if the first inner test or trajectory measurement failed.
The second trajectory contains only its own records. No failure policy is imposed. -/
theorem sgd_initialized_then_continue (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (train₁ train₂ test : Dataset)
    (trainName₁ trainName₂ : String) (batchSize₁ batchSize₂ : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s₀ s₁ s₂ : Void IO.RealWorld) (records₁ records₂ : List StepRecord)
    (middle final : TrainingState cfg Optim.MomentumSGD.State) (middleCounter next : SeedCounter)
    (measurement₁ measurement₂ : Except (MeasurementFailure test.size) ℚ)
    (trajectory₁ trajectory₂ : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (first : ModernClassifierExperiment.sgd B hB cfg α lam η β g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique s₀ =
        EST.Out.ok (.ok ((((records₁, middle), middleCounter), measurement₁), trajectory₁)) s₁)
    (second : sgd cfg α lam η middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique s₁ =
        EST.Out.ok (.ok ((((records₂, final), next), measurement₂), trajectory₂)) s₂) :
    ∃ batches₁ batches₂,
      trainingBatches train₁ trainName₁ batchSize₁ = .ok batches₁ ∧
      trainingBatches train₂ trainName₂ batchSize₂ = .ok batches₂ ∧
      Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) (sgdStart B hB cfg β)
        (prepare g batches₁) s₀ records₁ middle s₁ ∧
      Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) middle
        (prepare middleCounter batches₂) s₁ records₂ final s₂ ∧
      middleCounter = Nat.iterate advance batches₁.length g ∧
      next = Nat.iterate advance batches₂.length middleCounter ∧
      (withTrajectory (cfg := cfg) (State := Optim.MomentumSGD.State)
        (((records₁, middle), middleCounter),
          finalTestError testName testBatchSize (stream test)
            (evaluationSet test testNonempty testUnique) middle)).1.1 =
          ((records₁, middle), middleCounter) ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) middle = measurement₁ ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement₂ ∧
      trajectoryLoss records₁ = trajectory₁ ∧ trajectoryLoss records₂ = trajectory₂ ∧
      (records₂.map StepRecord.size).sum = train₂.size ∧
      next.seed = g.seed ∧
      next.counter = g.counter + 24 * (records₁.length + records₂.length) := by
  have firstContinued := first
  rw [sgd_initial_eq] at firstContinued
  obtain ⟨batches₁, prepared₁, actual₁, chronology₁, counter₁, data₁, lengths₁,
    sizes₁, count₁, seed₁, advance₁, measured₁, loss₁⟩ :=
    sgd_success cfg α lam η (sgdStart B hB cfg β) g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique
      s₀ s₁ records₁ middle middleCounter measurement₁ trajectory₁ firstContinued
  obtain ⟨batches₂, prepared₂, actual₂, chronology₂, counter₂, data₂, lengths₂,
    sizes₂, count₂, seed₂, advance₂, measured₂, loss₂⟩ :=
    sgd_success cfg α lam η middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique
      s₁ s₂ records₂ final next measurement₂ trajectory₂ second
  refine ⟨batches₁, batches₂, prepared₁, prepared₂, chronology₁, chronology₂,
    counter₁, counter₂, rfl, measured₁, measured₂, loss₁, loss₂, count₂,
    seed₂.trans seed₁, ?_⟩
  omega

/-- Every generated sample and row comes from the complete supplied dataset. -/
theorem sgdw_generated_pass (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (trained : TrainedResult cfg Optim.MomentumSGD.State)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (.ok ((trained, measurement), trajectory)) s') :
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches train trainName trainBatchSize = .ok batches ∧
      trainingPass train trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data train) = batches ∧
      (retained.map TrainingBatch.entries).toArray.flatten =
        Array.ofFn (fun position : Fin train.size =>
          (position, ModernClassifierLabelledData.sample (train.entry position))) ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length)
        (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          (retained[index].data train).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data train).images row =
            ModernClassifierMeasurement.classifierImage (train.entry original).image := by
  obtain ⟨batches, prepared, actual, measured, loss⟩ :=
    (sgdw_result_iff cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s s' trained measurement trajectory).1 returned
  obtain ⟨retained, pass, same, covered, positions, labels, count, total, rows⟩ :=
    generated_pass prepared
  exact ⟨batches, retained, prepared, pass, same, covered, positions, labels, count, total, rows⟩

/-- The original initialized caller is exactly continuation at its actual start state. -/
theorem sgdw_initial_eq (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    ModernClassifierExperiment.sgdw B hB cfg α lam η β g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique =
    sgdw cfg α lam η (sgdwStart B hB cfg β) g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique := rfl

/-- Two conditional whole returns: the second segment starts from the first returned
state and counter, even if the first inner test or trajectory measurement failed.
The second trajectory contains only its own records. No failure policy is imposed. -/
theorem sgdw_initialized_then_continue (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (train₁ train₂ test : Dataset)
    (trainName₁ trainName₂ : String) (batchSize₁ batchSize₂ : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s₀ s₁ s₂ : Void IO.RealWorld) (records₁ records₂ : List StepRecord)
    (middle final : TrainingState cfg Optim.MomentumSGD.State) (middleCounter next : SeedCounter)
    (measurement₁ measurement₂ : Except (MeasurementFailure test.size) ℚ)
    (trajectory₁ trajectory₂ : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (first : ModernClassifierExperiment.sgdw B hB cfg α lam η β g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique s₀ =
        EST.Out.ok (.ok ((((records₁, middle), middleCounter), measurement₁), trajectory₁)) s₁)
    (second : sgdw cfg α lam η middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique s₁ =
        EST.Out.ok (.ok ((((records₂, final), next), measurement₂), trajectory₂)) s₂) :
    ∃ batches₁ batches₂,
      trainingBatches train₁ trainName₁ batchSize₁ = .ok batches₁ ∧
      trainingBatches train₂ trainName₂ batchSize₂ = .ok batches₂ ∧
      Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) (sgdwStart B hB cfg β)
        (prepare g batches₁) s₀ records₁ middle s₁ ∧
      Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) middle
        (prepare middleCounter batches₂) s₁ records₂ final s₂ ∧
      middleCounter = Nat.iterate advance batches₁.length g ∧
      next = Nat.iterate advance batches₂.length middleCounter ∧
      (withTrajectory (cfg := cfg) (State := Optim.MomentumSGD.State)
        (((records₁, middle), middleCounter),
          finalTestError testName testBatchSize (stream test)
            (evaluationSet test testNonempty testUnique) middle)).1.1 =
          ((records₁, middle), middleCounter) ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) middle = measurement₁ ∧
      finalTestError testName testBatchSize (stream test)
        (evaluationSet test testNonempty testUnique) final = measurement₂ ∧
      trajectoryLoss records₁ = trajectory₁ ∧ trajectoryLoss records₂ = trajectory₂ ∧
      (records₂.map StepRecord.size).sum = train₂.size ∧
      next.seed = g.seed ∧
      next.counter = g.counter + 24 * (records₁.length + records₂.length) := by
  have firstContinued := first
  rw [sgdw_initial_eq] at firstContinued
  obtain ⟨batches₁, prepared₁, actual₁, chronology₁, counter₁, data₁, lengths₁,
    sizes₁, count₁, seed₁, advance₁, measured₁, loss₁⟩ :=
    sgdw_success cfg α lam η (sgdwStart B hB cfg β) g train₁ test
      trainName₁ batchSize₁ testName testBatchSize testNonempty testUnique
      s₀ s₁ records₁ middle middleCounter measurement₁ trajectory₁ firstContinued
  obtain ⟨batches₂, prepared₂, actual₂, chronology₂, counter₂, data₂, lengths₂,
    sizes₂, count₂, seed₂, advance₂, measured₂, loss₂⟩ :=
    sgdw_success cfg α lam η middle middleCounter train₂ test
      trainName₂ batchSize₂ testName testBatchSize testNonempty testUnique
      s₁ s₂ records₂ final next measurement₂ trajectory₂ second
  refine ⟨batches₁, batches₂, prepared₁, prepared₂, chronology₁, chronology₂,
    counter₁, counter₂, rfl, measured₁, measured₂, loss₁, loss₂, count₂,
    seed₂.trans seed₁, ?_⟩
  omega

end ModernClassifierContinuation
