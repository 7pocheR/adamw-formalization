import ModernClassifierContinuation

/-!
Bounded checks for continuation, stored-rate replacement and segment-local loss.
Full-classifier consequences are conditional on the actual caller returning.
No numerical classifier execution is asserted.
-/

namespace ModernClassifierContinuationChecks

open Spec TorchLean TorchLean.Data
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch prepare prepareBatch)
open ModernClassifierLabelledData (Dataset UniqueIds stream evaluationSet trainingBatches)
open ModernClassifierTrainedMeasurement
open ModernClassifierMeasurement (MeasurementFailure)
open ModernClassifierTrajectoryLoss (trajectoryLoss withTrajectory lossValue? decodeOne decodeFrom)
open ModernClassifierContinuation

private def word (bits : Nat) : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits bits

/-- A scalar optimizer record with nonzero moments and a nonzero counter. -/
private def adamHistory : Optim.Adam.State Binary32 Shape.scalar where
  learningRate := word 0x00000000
  beta1 := word 0x3F000000
  beta2 := word 0x3F000000
  epsilon := word 0x3F800000
  firstMoment := Tensor.scalar (word 0x3F800000)
  secondMoment := Tensor.scalar (word 0x40000000)
  stepCount := 5
  powers :=
    { first := Optim.scalarPowNat (word 0x3F000000) 5
      second := Optim.scalarPowNat (word 0x3F000000) 5
      first_eq := rfl
      second_eq := rfl }

private def adamWHistory : Optim.AdamW.State Binary32 Shape.scalar where
  learningRate := word 0x00000000
  weightDecay := word 0x3E800000
  beta1 := word 0x3F000000
  beta2 := word 0x3F000000
  epsilon := word 0x3F800000
  firstMoment := Tensor.scalar (word 0x3F800000)
  secondMoment := Tensor.scalar (word 0x40000000)
  stepCount := 5
  powers :=
    { first := Optim.scalarPowNat (word 0x3F000000) 5
      second := Optim.scalarPowNat (word 0x3F000000) 5
      first_eq := rfl
      second_eq := rfl }

private def adamHistoryList :
    StateList (AdamFamily Binary32) Binary32 [Shape.scalar] := .cons adamHistory .nil

private def adamWHistoryList :
    StateList (AdamWFamily Binary32) Binary32 [Shape.scalar] := .cons adamWHistory .nil

theorem adam_rate_history_check :
    (stateAt (setAdamRate (word 0x3F800000) adamHistoryList) (0 : Fin 1)).learningRate =
        word 0x3F800000 ∧
      (stateAt (setAdamRate (word 0x3F800000) adamHistoryList) (0 : Fin 1)).stepCount = 5 ∧
      (stateAt (setAdamRate (word 0x3F800000) adamHistoryList) (0 : Fin 1)).firstMoment =
        Tensor.scalar (word 0x3F800000) ∧
      (stateAt (setAdamRate (word 0x3F800000) adamHistoryList) (0 : Fin 1)).secondMoment =
        Tensor.scalar (word 0x40000000) := ⟨rfl, rfl, rfl, rfl⟩

theorem adamW_rate_history_check :
    (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList) (0 : Fin 1)).learningRate =
        word 0x3F800000 ∧
      (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList) (0 : Fin 1)).stepCount = 5 ∧
      (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList) (0 : Fin 1)).weightDecay =
        word 0x3E800000 ∧
      (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList) (0 : Fin 1)).firstMoment =
        Tensor.scalar (word 0x3F800000) ∧
      (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList) (0 : Fin 1)).secondMoment =
        Tensor.scalar (word 0x40000000) := ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The retained scalar moments really are nonzero words, not arbitrary named tensors. -/
theorem nonzero_moments_check :
    adamHistory.firstMoment.item ≠ word 0x00000000 ∧
      adamHistory.secondMoment.item ≠ word 0x00000000 := by
  change (Tensor.scalar (word 0x3F800000)).item ≠ word 0x00000000 ∧
    (Tensor.scalar (word 0x40000000)).item ≠ word 0x00000000
  simp only [Tensor.item_scalar] <;> decide +kernel

/-- A rate write cannot be mistaken for any fresh scalar Adam initializer. -/
theorem adam_rate_not_reset_check (setting : AdamSetting Binary32)
    (tensors : TensorPack Binary32 [Shape.scalar]) :
    setAdamRate (word 0x3F800000) adamHistoryList ≠ initAdam setting tensors := by
  intro equal
  have kept : (stateAt (setAdamRate (word 0x3F800000) adamHistoryList)
      (0 : Fin 1)).stepCount = 5 := rfl
  rw [equal] at kept
  obtain ⟨_, _, _, _, initial, _, _⟩ := initAdam_at setting tensors (0 : Fin 1)
  omega

/-- AdamW likewise retains counter five instead of resetting to zero. -/
theorem adamW_rate_not_reset_check (setting : AdamWSetting Binary32)
    (tensors : TensorPack Binary32 [Shape.scalar]) :
    setAdamWRate (word 0x3F800000) adamWHistoryList ≠ initAdamW setting tensors := by
  intro equal
  have kept : (stateAt (setAdamWRate (word 0x3F800000) adamWHistoryList)
      (0 : Fin 1)).stepCount = 5 := rfl
  rw [equal] at kept
  obtain ⟨_, _, _, _, _, initial, _, _⟩ := initAdamW_at setting tensors (0 : Fin 1)
  omega

/-- Updating optimizer rates cannot update the separately supplied coefficient counter. -/
theorem rate_counter_check (cfg : ModernShakeClassifier.ClassifierConfig) (lr : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) :
    (adamSetRate lr start, g).2 = g ∧ (adamSetRate lr start).tensors = start.tensors :=
  ⟨rfl, rfl⟩

private def fullBatch (images : Tensor Binary32 (ModernClassifierObjective.imageShape 2)) :
    DataBatch := ⟨2, by decide, images, fun _ => 2⟩

private def shortBatch (images : Tensor Binary32 (ModernClassifierObjective.imageShape 1)) :
    DataBatch := ⟨1, by decide, images, fun _ => 9⟩

/-- The partial batch consumes the next counter without restarting the coefficient sequence. -/
theorem partial_batch_counters_check
    (full : Tensor Binary32 (ModernClassifierObjective.imageShape 2))
    (short : Tensor Binary32 (ModernClassifierObjective.imageShape 1)) :
    (prepare ⟨13, 7⟩ [fullBatch full, shortBatch short]).map BatchInput.size = [2, 1] ∧
      (prepare ⟨13, 7⟩ [fullBatch full, shortBatch short]).map BatchInput.env =
        [⟨13, 7⟩, ⟨13, 31⟩] ∧
      Nat.iterate advance 2 (⟨13, 7⟩ : SeedCounter) = ⟨13, 55⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- The actual supplied-state operations retain tensors and each complete optimizer record
when a size-one partial batch follows a state at size two. -/
theorem partial_batch_transport_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (tensors : TensorPack Binary32 (ModernShakeClassifier.classifierShapes 2 (by decide) cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes 2 (by decide) cfg))
    (short : Tensor Binary32 (ModernClassifierObjective.imageShape 1))
    (i : Fin (ModernShakeClassifier.classifierShapes 2 (by decide) cfg).length) :
    let start : TrainingState cfg (AdamWFamily Binary32) :=
      ⟨2, by decide, tensors, states⟩
    let input := prepareBatch ⟨13, 31⟩ (shortBatch short)
    HEq (suppliedTensors start input) tensors ∧
      HEq (stateAt (suppliedStates start input)
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq
            2 1 (by decide) (by decide) cfg)) i)) (stateAt states i) ∧
      (stateAt (suppliedStates start input)
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq
            2 1 (by decide) (by decide) cfg)) i)).stepCount = (stateAt states i).stepCount ∧
      input.env = (⟨13, 31⟩ : SeedCounter) := by
  dsimp only
  exact ⟨ModernClassifierStateTransport.transport_heq 1 (by decide) tensors,
    ModernClassifierOptimizerTransport.stateAt_transportStates_heq 1 (by decide) states i,
    ModernClassifierOptimizerTransport.read_transportStates (State := AdamWFamily Binary32)
      (fun state => state.stepCount) 1 (by decide) states i, rfl⟩

/-- With no seeded inputs the supplied state and counter are unchanged, not initialized.
The labelled-data caller separately rejects an empty training dataset below. -/
theorem empty_seeded_continuation_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (s : Void IO.RealWorld) :
    ModernClassifierSeededSequence.adamWSequence cfg start g [] s =
      EST.Out.ok (.ok (([], start), g)) s := rfl

/-- Zero training batch size is rejected before this continuation can run. -/
theorem adam_zero_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    adam cfg lam start g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s := by
  apply (adam_preparation_failure_iff cfg lam start g train test
    trainName 0 testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: batchSize must be > 0")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_zero train trainName), rfl⟩

/-- Positive batching of empty data retains the original preparation error and token. -/
theorem adam_empty_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)
    (trainBatchSize : Nat) (positive : 0 < trainBatchSize) (empty : train.size = 0) :
    adam cfg lam start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s := by
  apply (adam_preparation_failure_iff cfg lam start g train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: empty sample stream")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_empty train trainName trainBatchSize positive empty), rfl⟩

/-- Zero training batch size is rejected before this continuation can run. -/
theorem adamW_zero_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    adamW cfg start g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s := by
  apply (adamW_preparation_failure_iff cfg start g train test
    trainName 0 testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: batchSize must be > 0")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_zero train trainName), rfl⟩

/-- Positive batching of empty data retains the original preparation error and token. -/
theorem adamW_empty_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)
    (trainBatchSize : Nat) (positive : 0 < trainBatchSize) (empty : train.size = 0) :
    adamW cfg start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s := by
  apply (adamW_preparation_failure_iff cfg start g train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: empty sample stream")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_empty train trainName trainBatchSize positive empty), rfl⟩

/-- Zero training batch size is rejected before this continuation can run. -/
theorem sgd_zero_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    sgd cfg α lam η start g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s := by
  apply (sgd_preparation_failure_iff cfg α lam η start g train test
    trainName 0 testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: batchSize must be > 0")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_zero train trainName), rfl⟩

/-- Positive batching of empty data retains the original preparation error and token. -/
theorem sgd_empty_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)
    (trainBatchSize : Nat) (positive : 0 < trainBatchSize) (empty : train.size = 0) :
    sgd cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s := by
  apply (sgd_preparation_failure_iff cfg α lam η start g train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: empty sample stream")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_empty train trainName trainBatchSize positive empty), rfl⟩

/-- Zero training batch size is rejected before this continuation can run. -/
theorem sgdw_zero_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    sgdw cfg α lam η start g train test
      trainName 0 testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: batchSize must be > 0"))) s := by
  apply (sgdw_preparation_failure_iff cfg α lam η start g train test
    trainName 0 testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: batchSize must be > 0")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_zero train trainName), rfl⟩

/-- Positive batching of empty data retains the original preparation error and token. -/
theorem sgdw_empty_preparation_check (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (g : SeedCounter) (train test : Dataset)
    (trainName testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld)
    (trainBatchSize : Nat) (positive : 0 < trainBatchSize) (empty : train.size = 0) :
    sgdw cfg α lam η start g train test
      trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
        EST.Out.ok (.error (.preparation (.batching s!"{trainName}: empty sample stream"))) s := by
  apply (sgdw_preparation_failure_iff cfg α lam η start g train test
    trainName trainBatchSize testName testBatchSize testNonempty testUnique s s
    (.batching s!"{trainName}: empty sample stream")).2
  exact ⟨ModernClassifierLabelledData.trainingBatches_error_iff.mpr
    (ModernClassifierLabelledData.trainingPass_empty train trainName trainBatchSize positive empty), rfl⟩


section Returned

variable (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (train test : Dataset) (trainName : String) (trainBatchSize : Nat)
    (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld)

/-- Conditional on actual preparation and the original seeded failure, no error or token changes. -/
theorem returned_failure_token_check (batches : List DataBatch)
    (failure : SequenceFailure ModernClassifierTrainingBatch.BatchFailure)
    (prepared : trainingBatches train trainName trainBatchSize = .ok batches)
    (failed : ModernClassifierSeededSequence.adamWSequence cfg start g batches s =
      EST.Out.ok (.error failure) s') :
    adamW cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.ok (.error (.training failure)) s' :=
  (adamW_training_failure_iff cfg start g train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' failure).2 ⟨batches, prepared, failed⟩

/-- A thrown training IO error is not converted to a returned measurement failure. -/
theorem thrown_error_token_check (batches : List DataBatch) (e : IO.Error)
    (prepared : trainingBatches train trainName trainBatchSize = .ok batches)
    (failed : ModernClassifierSeededSequence.adamWSequence cfg start g batches s =
      EST.Out.error e s') :
    adamW cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s = EST.Out.error e s' :=
  (adamW_throw_iff cfg start g train test trainName trainBatchSize
    testName testBatchSize testNonempty testUnique s s' e).2 ⟨batches, prepared, failed⟩

/-- Conditional whole-return consequence: an inner test failure keeps the actual trained
state/counter, chronology from the supplied start, and the separate trajectory outcome. -/
theorem measurement_failure_retains_continuation_check (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (failure : MeasurementFailure test.size)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adamW cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s =
        EST.Out.ok (.ok ((((records, final), next), .error failure), trajectory)) s') :
    ∃ batches, trainingBatches train trainName trainBatchSize = .ok batches ∧
      ModernClassifierSeededSequence.adamWSequence cfg start g batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      Chronology (adamWOptimize (Δ := SeedCounter) cfg) (adamWAction (Δ := SeedCounter) cfg)
        start (prepare g batches) s records final s' ∧
      next = Nat.iterate advance batches.length g ∧ trajectoryLoss records = trajectory := by
  obtain ⟨batches, prepared, actual, chronology, counter, data, lengths, sizes,
    count, seed, advances, measured, loss⟩ :=
    adamW_success cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s s' records final next (.error failure) trajectory returned
  exact ⟨batches, prepared, actual, chronology, counter, loss⟩

/-- Conditional whole-call check: counter five reaches the first actual batch;
the supplied optimizer record is transported intact, not reconstructed by an initializer. -/
theorem continued_nonzero_counter_check (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (i : Fin (ModernShakeClassifier.classifierShapes start.size start.positive cfg).length)
    (five : (stateAt start.optimizerStates i).stepCount = 5)
    (returned : adamW cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s =
        EST.Out.ok (.ok ((((records, final), next), measurement), trajectory)) s') :
    ∃ (first : DataBatch) (rest : List DataBatch)
      (batch : ModernClassifierTrainingBatch.BatchResult
        (adamWOptimize cfg (prepareBatch g first)
          (suppliedTensors start (prepareBatch g first))
          (suppliedStates start (prepareBatch g first)))) (token : Void IO.RealWorld),
      trainingBatches train trainName trainBatchSize = .ok (first :: rest) ∧
      adamWAction cfg (prepareBatch g first)
        (suppliedTensors start (prepareBatch g first))
        (suppliedStates start (prepareBatch g first)) s = EST.Out.ok (.ok batch) token ∧
      (stateAt (suppliedStates start (prepareBatch g first))
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq start.size first.size
            start.positive first.positive cfg)) i)).stepCount = 5 ∧
      HEq (stateAt (suppliedStates start (prepareBatch g first))
        (Fin.cast (congrArg List.length
          (ModernClassifierStateTransport.classifierShapes_batch_eq start.size first.size
            start.positive first.positive cfg)) i)) (stateAt start.optimizerStates i) := by
  obtain ⟨batches, prepared, actual, chronology, counter, data, lengths, sizes,
    count, seed, advances, measured, loss⟩ :=
    adamW_success cfg start g train test trainName trainBatchSize testName testBatchSize
      testNonempty testUnique s s' records final next measurement trajectory returned
  have positive := (ModernClassifierLabelledData.trainingBatches_success_iff
    train trainName trainBatchSize).1 ⟨batches, prepared⟩
  cases batches with
  | nil =>
      have total := (ModernClassifierLabelledData.trainingBatches_sizes prepared).2
      simp only [List.map_nil, List.sum_nil] at total
      omega
  | cons first rest =>
      cases chronology with
      | cons batch firstAction tail =>
          refine ⟨first, rest, batch, _, prepared, firstAction, ?_, ?_⟩
          · exact (ModernClassifierOptimizerTransport.read_transportStates
              (State := AdamWFamily Binary32) (fun state => state.stepCount)
              first.size first.positive start.optimizerStates i).trans five
          · exact ModernClassifierOptimizerTransport.stateAt_transportStates_heq
              first.size first.positive start.optimizerStates i

end Returned

private def record (size bits : Nat) : StepRecord :=
  ⟨size, Tensor.scalar (word bits)⟩

private theorem record_value (size bits : Nat) :
    lossValue? (record size bits) =
      FloatLib.Floats.ExecFloat.Binary.toRat? (word bits) := by
  simp only [lossValue?, record, Tensor.item_scalar, ModernBinaryTop1.scoreValue?]

private theorem zero_record (size : Nat) : lossValue? (record size 0x00000000) = some 0 := by
  rw [record_value]
  decide +kernel

private theorem one_record (size : Nat) : lossValue? (record size 0x3F800000) = some 1 := by
  rw [record_value]
  decide +kernel

private theorem record_decodes {size bits : Nat} {value : ℚ} (positive : 0 < size)
    (decoded : lossValue? (record size bits) = some value) :
    decodeOne (record size bits) = .ok { examples := size, value := value } := by
  have sizeEq : (record size bits).size = size := rfl
  simp only [decodeOne, sizeEq, if_neg (Nat.ne_of_gt positive), decoded]

/-- The first segment has mean zero, the second mean one; their cumulative mean is 1/3. -/
theorem segment_local_loss_check :
    trajectoryLoss [record 2 0x00000000] = .ok ([{ examples := 2, value := 0 }], 0) ∧
      trajectoryLoss [record 1 0x3F800000] = .ok ([{ examples := 1, value := 1 }], 1) ∧
      trajectoryLoss [record 2 0x00000000, record 1 0x3F800000] =
        .ok ([{ examples := 2, value := 0 }, { examples := 1, value := 1 }], (1 / 3 : ℚ)) := by
  refine ⟨?_, ?_, ?_⟩
  · apply ModernClassifierTrajectoryLoss.trajectoryLoss_of_decode
    · simp
    · simp only [decodeFrom, record_decodes (by decide : 0 < 2) (zero_record 2)]
    · decide +kernel
  · apply ModernClassifierTrajectoryLoss.trajectoryLoss_of_decode
    · simp
    · simp only [decodeFrom, record_decodes (by decide : 0 < 1) (one_record 1)]
    · decide +kernel
  · apply ModernClassifierTrajectoryLoss.trajectoryLoss_of_decode
    · simp
    · simp only [decodeFrom, record_decodes (by decide : 0 < 2) (zero_record 2),
        record_decodes (by decide : 0 < 1) (one_record 1)]
    · decide +kernel

/-- The actual result augmenter uses the second segment only and retains an inner test failure. -/
theorem measured_segment_not_cumulative_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (n : Nat) (failure : MeasurementFailure n) :
    (withTrajectory (cfg := cfg) (State := AdamWFamily Binary32) (n := n)
      ((([record 1 0x3F800000], final), next), .error failure)).2 =
        .ok ([{ examples := 1, value := 1 }], 1) ∧
      (withTrajectory (cfg := cfg) (State := AdamWFamily Binary32) (n := n)
        ((([record 1 0x3F800000], final), next), .error failure)).1.1 =
          (([record 1 0x3F800000], final), next) ∧
      (1 : ℚ) ≠ 1 / 3 :=
  ⟨segment_local_loss_check.2.1, rfl, by decide +kernel⟩

#print axioms adam_rate_history_check
#print axioms adamW_rate_history_check
#print axioms nonzero_moments_check
#print axioms adam_rate_not_reset_check
#print axioms adamW_rate_not_reset_check
#print axioms rate_counter_check
#print axioms partial_batch_counters_check
#print axioms partial_batch_transport_check
#print axioms empty_seeded_continuation_check
#print axioms returned_failure_token_check
#print axioms thrown_error_token_check
#print axioms measurement_failure_retains_continuation_check
#print axioms continued_nonzero_counter_check
#print axioms segment_local_loss_check
#print axioms measured_segment_not_cumulative_check
#print axioms adam_zero_preparation_check
#print axioms adam_empty_preparation_check
#print axioms ModernClassifierContinuation.adam_result_iff
#print axioms ModernClassifierContinuation.adam_preparation_failure_iff
#print axioms ModernClassifierContinuation.adam_training_failure_iff
#print axioms ModernClassifierContinuation.adam_throw_iff
#print axioms ModernClassifierContinuation.adam_success
#print axioms ModernClassifierContinuation.adam_generated_pass
#print axioms ModernClassifierContinuation.adam_measurements
#print axioms ModernClassifierContinuation.adam_initial_eq
#print axioms ModernClassifierContinuation.adam_initialized_then_continue
#print axioms adamW_zero_preparation_check
#print axioms adamW_empty_preparation_check
#print axioms ModernClassifierContinuation.adamW_result_iff
#print axioms ModernClassifierContinuation.adamW_preparation_failure_iff
#print axioms ModernClassifierContinuation.adamW_training_failure_iff
#print axioms ModernClassifierContinuation.adamW_throw_iff
#print axioms ModernClassifierContinuation.adamW_success
#print axioms ModernClassifierContinuation.adamW_generated_pass
#print axioms ModernClassifierContinuation.adamW_measurements
#print axioms ModernClassifierContinuation.adamW_initial_eq
#print axioms ModernClassifierContinuation.adamW_initialized_then_continue
#print axioms sgd_zero_preparation_check
#print axioms sgd_empty_preparation_check
#print axioms ModernClassifierContinuation.sgd_result_iff
#print axioms ModernClassifierContinuation.sgd_preparation_failure_iff
#print axioms ModernClassifierContinuation.sgd_training_failure_iff
#print axioms ModernClassifierContinuation.sgd_throw_iff
#print axioms ModernClassifierContinuation.sgd_success
#print axioms ModernClassifierContinuation.sgd_generated_pass
#print axioms ModernClassifierContinuation.sgd_measurements
#print axioms ModernClassifierContinuation.sgd_initial_eq
#print axioms ModernClassifierContinuation.sgd_initialized_then_continue
#print axioms sgdw_zero_preparation_check
#print axioms sgdw_empty_preparation_check
#print axioms ModernClassifierContinuation.sgdw_result_iff
#print axioms ModernClassifierContinuation.sgdw_preparation_failure_iff
#print axioms ModernClassifierContinuation.sgdw_training_failure_iff
#print axioms ModernClassifierContinuation.sgdw_throw_iff
#print axioms ModernClassifierContinuation.sgdw_success
#print axioms ModernClassifierContinuation.sgdw_generated_pass
#print axioms ModernClassifierContinuation.sgdw_measurements
#print axioms ModernClassifierContinuation.sgdw_initial_eq
#print axioms ModernClassifierContinuation.sgdw_initialized_then_continue
#print axioms ModernClassifierContinuation.adamSetRate_state
#print axioms ModernClassifierContinuation.adamSetRate_fields
#print axioms ModernClassifierContinuation.adamSetRate_restore_at
#print axioms ModernClassifierContinuation.adamWSetRate_state
#print axioms ModernClassifierContinuation.adamWSetRate_fields
#print axioms ModernClassifierContinuation.adamWSetRate_restore_at

end ModernClassifierContinuationChecks
