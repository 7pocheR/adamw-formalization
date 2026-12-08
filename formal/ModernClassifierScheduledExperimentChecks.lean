import ModernClassifierScheduledExperiment

/-!
Bounded scalar and loader checks, plus structural consequences of one whole
actual Adam/AdamW return. These statements execute no classifier training.
Kernel reduction is confined to a four-index scalar schedule, word constants,
small generator transitions and batch metadata. No checking limits are changed.
-/

namespace ModernClassifierScheduledExperimentChecks

open Spec TorchLean TorchLean.Data
open ModernClassifierScheduledExperiment
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierLabelledData (Dataset UniqueIds TrainingBatch RawBatch stream)
open ModernClassifierSeededSequence (DataBatch)

def twoPass : Protocol := ⟨2, 2, 2, "train", "test"⟩

theorem finite_domain : twoPass.Valid 3 ∧ twoPass.batches 3 = 2 ∧ twoPass.updates 3 = 4 := by
  decide +kernel

theorem schedule_words :
    Scalar.word Scalar.one = 0x3f800000 ∧ Scalar.word Scalar.half = 0x3f000000 ∧
    Scalar.word Scalar.pi = 0x40490fdb ∧
    Scalar.word (Scalar.phase 4 0) = 0x3e800000 ∧
    Scalar.word (Scalar.phase 4 1) = 0x3f000000 ∧
    Scalar.word (Scalar.phase 4 3) = 0x3f800000 ∧
    Scalar.word (Scalar.angle 4 0) = 0x3f490fdb := by
  decide +kernel

private def scheduleAccepted (total index : Nat) (base : Binary32) : Bool :=
  match Scalar.sample total index base with
  | .error _ => false
  | .ok _ => true

/-- This checks the software kernel, not an ideal-cosine endpoint identity. -/
theorem four_scalar_calls :
    (List.range 4).map (fun index => scheduleAccepted 4 index Scalar.one) =
      [true, true, true, true] := by
  decide +kernel

theorem invalid_scalar_domains :
    scheduleAccepted 0 0 Scalar.one = false ∧
    scheduleAccepted 4 4 Scalar.one = false ∧
    scheduleAccepted (2 ^ 24 + 1) 0 Scalar.one = false ∧
    scheduleAccepted 4 0 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0xbf800000) = false ∧
    scheduleAccepted 4 0 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x7f800000) = false ∧
    scheduleAccepted 4 0 (FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x7fc00000) = false := by
  decide +kernel

private def history : Optim.AdamW.State Binary32 Shape.scalar where
  learningRate := Scalar.one
  beta1 := Scalar.half
  beta2 := Scalar.half
  epsilon := Scalar.half
  weightDecay := Scalar.half
  firstMoment := Tensor.full Shape.scalar Scalar.one
  secondMoment := Tensor.full Shape.scalar (Scalar.castNat 2)
  stepCount := 7

theorem nonzero_history (lr : Binary32) :
    (withAdamWRate lr history).learningRate = lr ∧
    (withAdamWRate lr history).stepCount = 7 ∧
    (withAdamWRate lr history).firstMoment = Tensor.full Shape.scalar Scalar.one ∧
    (withAdamWRate lr history).secondMoment = Tensor.full Shape.scalar (Scalar.castNat 2) ∧
    (withAdamWRate lr history).powers = history.powers ∧
    (withAdamWRate lr history).weightDecay = Scalar.half := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem cached_nonzero_words :
    Scalar.word history.firstMoment.item = 0x3f800000 ∧
    Scalar.word history.secondMoment.item = 0x40000000 ∧
    Scalar.word history.powers.first = 0x3c000000 ∧
    Scalar.word history.powers.second = 0x3c000000 := by
  decide +kernel

theorem four_indices (first second : BatchInput SeedCounter) :
    (indexedInputs 0 [first, second]).map Prod.fst ++
      (indexedInputs 2 [first, second]).map Prod.fst = [0, 1, 2, 3] := rfl

theorem coefficient_history (seed counter : Nat) :
    (Nat.iterate advance 2 (⟨seed, counter⟩ : SeedCounter)).counter = counter + 48 ∧
    (Nat.iterate advance 2 (Nat.iterate advance 2 (⟨seed, counter⟩ : SeedCounter))).counter =
      counter + 96 := by
  constructor
  · simpa using (ModernClassifierRandomness.iterate_advance ⟨seed, counter⟩ 2).2
  · have first := (ModernClassifierRandomness.iterate_advance ⟨seed, counter⟩ 2).2
    have second := (ModernClassifierRandomness.iterate_advance
      (Nat.iterate advance 2 ⟨seed, counter⟩) 2).2
    rw [second, first] <;> omega

theorem augmentation_history (data : Dataset) (three : data.size = 3) (initial : SeedCounter) :
    let first := ModernClassifierPreprocessing.trainingDataset data initial
    let second := ModernClassifierPreprocessing.trainingDataset data first.2
    first.2.counter = initial.counter + 9 ∧ second.2.counter = initial.counter + 18 := by
  dsimp only
  have first := (ModernClassifierPreprocessing.trainingDataset_counter data initial).2
  have second := (ModernClassifierPreprocessing.trainingDataset_counter data
    (ModernClassifierPreprocessing.trainingDataset data initial).2).2
  rw [three] at first second
  constructor <;> omega

/-- Batch metadata depends on the emitted stream length, not its image values. -/
theorem three_sizes {data : Dataset} (three : data.size = 3) {name : String} {seed : Nat}
    {prepared : ModernClassifierShuffle.PreparedPass data}
    (returned : ModernClassifierShuffle.prepare data name 2 seed = .ok prepared) :
    prepared.data.map DataBatch.size = [2, 1] := by
  obtain ⟨raw, batched, saved, _⟩ := ModernClassifierShuffle.prepare_spec returned
  have sizes := congrArg (List.map Array.size) saved
  have sourceSize : (SampleStream.shuffle seed
      (ModernEvaluationBatchCoverage.indexed (stream data))).stream.size = 3 :=
    (ModernClassifierShuffle.shuffle_size seed _).trans three
  have arraySize : (SampleStream.shuffle seed
      (ModernEvaluationBatchCoverage.indexed (stream data))).stream.toArray.size = 3 := by
    simpa only [SampleStream.toArray, Array.size_ofFn] using sourceSize
  have rawSizes : raw.toList.map Array.size = [2, 1] := by
    rw [(ModernEvaluationBatchCoverage.batches_spec batched).2.2,
      Array.toList_map, Array.toList_range, sourceSize, arraySize]
    change [((SampleStream.shuffle seed
        (ModernEvaluationBatchCoverage.indexed (stream data))).stream.toArray.extract 0 2).size,
      ((SampleStream.shuffle seed
        (ModernEvaluationBatchCoverage.indexed (stream data))).stream.toArray.extract 2 3).size] =
      [2, 1]
    simp only [Array.size_extract, arraySize]
    decide +kernel
  rw [rawSizes] at sizes
  simpa only [ModernClassifierShuffle.PreparedPass.data, List.map_map, Function.comp_def,
    TrainingBatch.data] using sizes

theorem two_fresh_preparations (data : Dataset) (three : data.size = 3)
    (augmentation : SeedCounter) (shuffleSeed : Nat) :
    let firstData := ModernClassifierPreprocessing.trainingDataset data augmentation
    let secondData := ModernClassifierPreprocessing.trainingDataset data firstData.2
    ∃ first : ModernClassifierShuffle.PreparedPass firstData.1,
      ∃ second : ModernClassifierShuffle.PreparedPass secondData.1,
        ModernClassifierShuffle.prepare firstData.1 "train" 2 shuffleSeed = .ok first ∧
        ModernClassifierShuffle.prepare secondData.1 "train" 2 first.nextLoader.seed = .ok second ∧
        first.data.map DataBatch.size = [2, 1] ∧ second.data.map DataBatch.size = [2, 1] ∧
        first.nextLoader.seed = Nat.iterate ModernClassifierShuffle.next 3 shuffleSeed ∧
        second.nextLoader.seed = Nat.iterate ModernClassifierShuffle.next 3 first.nextLoader.seed := by
  dsimp only
  let firstData := ModernClassifierPreprocessing.trainingDataset data augmentation
  let secondData := ModernClassifierPreprocessing.trainingDataset data firstData.2
  have firstSize : firstData.1.size = 3 := three
  have secondSize : secondData.1.size = 3 := three
  obtain ⟨first, firstReturned⟩ :=
    (ModernClassifierShuffle.prepare_success_iff firstData.1 "train" 2 shuffleSeed).2
      ⟨by decide, by rw [firstSize]; decide⟩
  obtain ⟨second, secondReturned⟩ :=
    (ModernClassifierShuffle.prepare_success_iff secondData.1 "train" 2 first.nextLoader.seed).2
      ⟨by decide, by rw [secondSize]; decide⟩
  refine ⟨first, second, firstReturned, secondReturned,
    three_sizes firstSize firstReturned, three_sizes secondSize secondReturned, ?_, ?_⟩
  · simpa only [firstSize] using ModernClassifierShuffle.prepare_nextSeed firstReturned
  · simpa only [secondSize] using ModernClassifierShuffle.prepare_nextSeed secondReturned

/-- No independent per-pass execution premise: the complete concrete return
provides the actual two-pass trace and each pass's paired measurements. -/
theorem adamW_two_complete (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (train test : Dataset) (three : train.size = 3)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting twoPass train test nonempty unique generators world =
      .ok (.ok result) finalWorld) (complete : result.stopped = none) :
    result.completed.length = 2 ∧ result.completed.map PassRecord.pass = [0, 1] ∧
      ∀ record ∈ result.completed,
        ∃ pass before after start finish,
          PassSuccess (adamWStep cfg (twoPass.updates train.size) setting.learningRate)
            twoPass train test nonempty unique pass before start record after finish ∧
          record.test = testAt twoPass test nonempty unique after.2.augmentation after.1 ∧
          record.trajectory = ModernClassifierTrajectoryLoss.trajectoryLoss record.records ∧
          (record.records.map StepRecord.size).sum = 3 ∧
          record.records.map StepRecord.size = [2, 1] ∧
          after.2.augmentation.counter = before.2.augmentation.counter + 9 ∧
          after.2.shake.counter = before.2.shake.counter + 48 ∧
          after.2.shuffle = Nat.iterate ModernClassifierShuffle.next 3 before.2.shuffle := by
  obtain ⟨_, _, trace⟩ := adamW_return cfg setting twoPass train test nonempty unique
    generators world finalWorld result returned
  have length : result.completed.length = 2 := trace.complete_length complete
  have order := (adamW_order cfg setting twoPass train test nonempty unique generators
    world finalWorld result returned).1
  rw [length] at order
  refine ⟨length, order, ?_⟩
  intro record member
  obtain ⟨pass, before, after, start, finish, passReturned⟩ :=
    RunTrace.member (Carried := Carried cfg (AdamWFamily Binary32))
      (testSize := test.size) trace record member
  have success := adamWPass_success cfg setting.learningRate twoPass train test nonempty unique
    pass before start finish record after passReturned
  obtain ⟨prepared, preparedReturn, recordsSizes⟩ :=
    PassSuccess.records_sizes (cfg := cfg) (State := AdamWFamily Binary32)
      (step := adamWStep cfg (twoPass.updates train.size) setting.learningRate)
      (adamWStep_size cfg (twoPass.updates train.size) setting.learningRate) success
  have preparedSize :
      (ModernClassifierPreprocessing.trainingDataset train before.2.augmentation).1.size = 3 :=
    (ModernClassifierPreprocessing.trainingDataset_size train before.2.augmentation).trans three
  have exactSizes : record.records.map StepRecord.size = [2, 1] :=
    recordsSizes.trans (three_sizes
      (data := (ModernClassifierPreprocessing.trainingDataset train before.2.augmentation).1)
      preparedSize preparedReturn)
  rcases PassSuccess.quantities (cfg := cfg) (State := AdamWFamily Binary32)
      (step := adamWStep cfg (twoPass.updates train.size) setting.learningRate)
      (adamWStep_size cfg (twoPass.updates train.size) setting.learningRate) success with
    ⟨_, _, _, _, measured, loss, _, denominator, augmentation, shuffle, shake, _⟩
  have batchCount : twoPass.batches train.size = 2 := by
    simpa only [three] using finite_domain.2.1
  have augCount := (congrArg SeedCounter.counter augmentation).trans
    (ModernClassifierPreprocessing.trainingDataset_counter train before.2.augmentation).2
  rw [three] at augCount
  have shakeCount := (congrArg SeedCounter.counter shake).trans
    (ModernClassifierRandomness.iterate_advance before.2.shake (twoPass.batches train.size)).2
  rw [batchCount] at shakeCount
  exact ⟨pass, before, after, start, finish, success, measured, loss, denominator.trans three,
    exactSizes, augCount, shakeCount, by simpa only [three] using shuffle⟩

theorem adam_two_complete (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (train test : Dataset) (three : train.size = 3)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamFamily Binary32)) test.size)
    (returned : adam cfg setting lam twoPass train test nonempty unique generators world =
      .ok (.ok result) finalWorld) (complete : result.stopped = none) :
    result.completed.length = 2 ∧ result.completed.map PassRecord.pass = [0, 1] ∧
      ∀ record ∈ result.completed,
        record.records.map StepRecord.size = [2, 1] ∧ (record.records.map StepRecord.size).sum = 3 := by
  obtain ⟨_, _, trace⟩ := adam_return cfg setting lam twoPass train test nonempty unique
    generators world finalWorld result returned
  have length : result.completed.length = 2 := trace.complete_length complete
  have order := (adam_order cfg setting lam twoPass train test nonempty unique generators
    world finalWorld result returned).1
  rw [length] at order
  refine ⟨length, order, ?_⟩
  intro record member
  obtain ⟨pass, before, after, start, finish, passReturned⟩ :=
    RunTrace.member (Carried := Carried cfg (AdamFamily Binary32))
      (testSize := test.size) trace record member
  have success := adamPass_success cfg lam setting.learningRate twoPass train test nonempty unique
    pass before start finish record after passReturned
  obtain ⟨prepared, preparedReturn, sizes⟩ :=
    PassSuccess.records_sizes (cfg := cfg) (State := AdamFamily Binary32)
      (step := adamStep cfg lam (twoPass.updates train.size) setting.learningRate)
      (adamStep_size cfg lam (twoPass.updates train.size) setting.learningRate) success
  have preparedSize :
      (ModernClassifierPreprocessing.trainingDataset train before.2.augmentation).1.size = 3 :=
    (ModernClassifierPreprocessing.trainingDataset_size train before.2.augmentation).trans three
  have exactSizes : record.records.map StepRecord.size = [2, 1] :=
    sizes.trans (three_sizes
      (data := (ModernClassifierPreprocessing.trainingDataset train before.2.augmentation).1)
      preparedSize preparedReturn)
  exact ⟨exactSizes, congrArg List.sum exactSizes⟩

theorem adamW_stop_in_second_pass (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting twoPass train test nonempty unique generators world =
      .ok (.ok result) finalWorld) (stop : Stop) (stopped : result.stopped = some stop)
    (second : stop.pass = 1) :
    result.completed.length = 1 ∧ result.completed.map PassRecord.pass = [0] ∧
      ∃ entryWorld, PassStopped (adamWStep cfg (twoPass.updates train.size) setting.learningRate)
        twoPass train 1 result.lastComplete entryWorld stop.failure finalWorld := by
  obtain ⟨_, _, trace⟩ := adamW_return cfg setting twoPass train test nonempty unique
    generators world finalWorld result returned
  have index := trace.stop_index stop stopped
  have length : result.completed.length = 1 := by omega
  have order := (adamW_order cfg setting twoPass train test nonempty unique generators
    world finalWorld result returned).1
  rw [length] at order
  refine ⟨length, order, ?_⟩
  simpa only [second] using adamW_stop cfg setting twoPass train test nonempty unique generators
    world finalWorld result returned stop stopped

theorem independent_measurement_failures {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (before after : Generators) (records : List StepRecord) (checkpoint : TrainingState cfg State)
    (testFailure : ModernClassifierMeasurement.MeasurementFailure test.size)
    (lossFailure : ModernClassifierTrajectoryLoss.Failure)
    (testFailed : testAt twoPass test nonempty unique after.augmentation checkpoint = .error testFailure)
    (lossFailed : ModernClassifierTrajectoryLoss.trajectoryLoss records = .error lossFailure) :
    let record := measuredRecord twoPass test nonempty unique 0 0 [] before after records checkpoint
    record.test = .error testFailure ∧ record.trajectory = .error lossFailure ∧
      record.after = after ∧ record.records = records := by
  dsimp only [measuredRecord]
  exact ⟨testFailed, lossFailed, rfl, rfl⟩

#print axioms Scalar.sample
#print axioms Scalar.Sample.meaning
#print axioms adam_return
#print axioms adamW_return
#print axioms adam_curve
#print axioms adamW_curve
#print axioms adam_stop
#print axioms adamW_stop
#print axioms adamStep_shared
#print axioms adamWStep_shared
#print axioms adam_no_uncaught
#print axioms adamW_no_uncaught
#print axioms adamW_two_complete
#print axioms adam_two_complete
#print axioms adamW_stop_in_second_pass

end ModernClassifierScheduledExperimentChecks
