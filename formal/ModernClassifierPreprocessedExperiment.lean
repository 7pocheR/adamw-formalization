import ModernClassifierPreprocessing
import ModernClassifierExperiment

/-!
The designated preprocessing is pure preparation before the existing experiment.
Training visits the original indices in order; validation normalizes the supplied
test entries. Their original labels and identities are retained. The prepared
augmentation post-state is paired with every ordinary return, including an
Except failure. A thrown IO error instead propagates unchanged with its original
world token and does not return a pair. Its pure preparation state is still
derivable from the inputs.

Augmentation and Shake inputs occupy distinct fields; initializer inputs remain
in the existing ClassifierConfig. Field separation does not prove unequal keys,
uniformity or independence. This deterministic preparation is not a statement
about mutable runtime random consumption. The composition establishes neither
byte provenance nor a historical figure, continued multi-epoch curve, schedule,
native execution or empirical optimizer advantage.
-/

namespace ModernClassifierPreprocessedExperiment

open Spec TorchLean TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch prepare)
open ModernClassifierMeasurement (MeasurementFailure classifierImage)
open ModernClassifierTrainedMeasurement
open ModernClassifierLabelledData
open ModernClassifierPreprocessing
open ModernClassifierTrajectoryLoss (trajectoryLoss LossMeaning)
open ModernClassifierTrainingBatch (io_bind_ok io_bind_error)

/-- Separate inputs, without a statistical independence assertion.
Initializer seeds remain in the separately supplied ClassifierConfig. -/
structure GeneratorInputs where
  augmentation : SeedCounter
  shake : SeedCounter

private def retain {α : Type} (state : SeedCounter) (action : IO α) :
    IO (SeedCounter × α) :=
  action >>= fun outcome => pure (state, outcome)

private theorem retain_world {α : Type} (state : SeedCounter) (action : IO α)
    (s : Void IO.RealWorld) :
    retain state action s = match action s with
      | .error error token => EST.Out.error error token
      | .ok outcome token => EST.Out.ok (state, outcome) token := by
  cases returned : action s with
  | error error token => exact io_bind_error returned
  | ok outcome token => exact io_bind_ok returned

private theorem retain_return_iff {α : Type} (state : SeedCounter) (action : IO α)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (outcome : α) :
    retain state action s = EST.Out.ok (post, outcome) s' ↔
      post = state ∧ action s = EST.Out.ok outcome s' := by
  constructor
  · intro returned
    rw [retain_world] at returned
    cases actual : action s with
    | error error token =>
        simp only [actual] at returned <;> cases returned
    | ok value token =>
        simp only [actual] at returned
        injection returned with pair tokenEq
        have stateEq : state = post := congrArg Prod.fst pair
        have valueEq : value = outcome := congrArg Prod.snd pair
        subst post
        subst outcome
        subst s'
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, returned⟩
    rw [retain_world, returned]

private theorem retain_throw_iff {α : Type} (state : SeedCounter) (action : IO α)
    (s s' : Void IO.RealWorld) (error : IO.Error) :
    retain state action s = EST.Out.error error s' ↔
      action s = EST.Out.error error s' := by
  constructor
  · intro returned
    rw [retain_world] at returned
    cases actual : action s with
    | error value token =>
        simp only [actual] at returned
        injection returned with errorEq tokenEq
        subst error
        subst s'
        rfl
    | ok value token =>
        simp only [actual] at returned <;> cases returned
  · intro returned
    rw [retain_world, returned]

private theorem validationNonempty (test : Dataset) (state : SeedCounter)
    (positive : 0 < test.size) : 0 < (validationDataset test state).1.size :=
  Nat.lt_of_lt_of_eq (k := (validationDataset test state).1.size)
    positive (validationDataset_size test state).symm

private def preparedAction {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (action : (train test : Dataset) → String → Nat → String → Nat →
      (positive : 0 < test.size) → UniqueIds test →
      IO (Except ModernClassifierExperiment.Failure
        (ModernClassifierExperiment.Result cfg State test.size)))
    (trained : Dataset × SeedCounter)
    (testSize : Nat) (testEntry : Fin testSize → Example)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < testSize) (testUnique : UniqueIds ⟨testSize, testEntry⟩) :
    IO (Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg State testSize)) :=
  let test : Dataset := ⟨testSize, testEntry⟩
  let tested := validationDataset test trained.2
  action trained.1 tested.1 trainName trainBatchSize testName testBatchSize
    (validationNonempty test trained.2 testNonempty)
    (validationDataset_unique test trained.2 testUnique)

private def preparedFinalTestError {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (name : String) (batchSize testSize : Nat) (testEntry : Fin testSize → Example)
    (state : SeedCounter) (testNonempty : 0 < testSize)
    (testUnique : UniqueIds ⟨testSize, testEntry⟩) (final : TrainingState cfg State) :
    Except (MeasurementFailure testSize) ℚ :=
  let test : Dataset := ⟨testSize, testEntry⟩
  let tested := (validationDataset test state).1
  let associated : AdamW.EvaluationSet testSize 10 :=
    evaluationSet tested (validationNonempty test state testNonempty)
      (validationDataset_unique test state testUnique)
  finalTestError name batchSize (stream tested) associated final

private def preparedCheckpointEvaluation {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (name : String) (batchSize testSize : Nat) (testEntry : Fin testSize → Example)
    (state : SeedCounter) (testNonempty : 0 < testSize)
    (testUnique : UniqueIds ⟨testSize, testEntry⟩) (final : TrainingState cfg State) :
    Except (MeasurementFailure testSize) (ModernTop1.Evaluation testSize) :=
  let test : Dataset := ⟨testSize, testEntry⟩
  let original : AdamW.EvaluationSet testSize 10 :=
    evaluationSet test testNonempty testUnique
  ModernClassifierMeasurement.checkpointEvaluation name batchSize
    (stream (validationDataset test state).1) original cfg
    final.size final.positive final.tensors

private theorem transformed_pass {train : Dataset} {state : SeedCounter}
    {name : String} {batchSize : Nat} {batches : List DataBatch}
    (prepared : trainingBatches (trainingDataset train state).1 name batchSize = .ok batches) :
    ∃ retained : List (TrainingBatch train.size),
      trainingPass (trainingDataset train state).1 name batchSize = .ok retained ∧
      retained.map (TrainingBatch.data (trainingDataset train state).1) = batches ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + batchSize - 1) / batchSize ∧
      (batches.map DataBatch.size).sum = train.size ∧
      ∀ (index : Nat) (below : index < retained.length) (row : Fin retained[index].entries.size),
        ∃ position : index * batchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * batchSize + row.val, position⟩
          retained[index].positions[row.val]? = some original ∧
          ((trainingDataset train state).1.entry original).exampleId = (train.entry original).exampleId ∧
          (retained[index].data (trainingDataset train state).1).labels row =
            (train.entry original).label ∧
          Tensor.unstack (retained[index].data (trainingDataset train state).1).images row =
            classifierImage (toTensor (trainingImage (train.entry original).image
              (rowState state original.val)).image) := by
  obtain ⟨retained, pass, same, covered, positions, labels, count, total, rows⟩ :=
    ModernClassifierExperiment.generated_pass prepared
  refine ⟨retained, pass, same, positions, ?_, count, total, ?_⟩
  · exact labels.trans (congrArg (fun entries : Fin train.size → Fin 10 => List.ofFn entries)
      (funext fun position => trainingDataset_label train state position))
  · intro index below row
    obtain ⟨position, located, label, image, target, oneHot⟩ :=
      trainingPass_row pass index below row
    refine ⟨position, located, trainingDataset_id _ _ _, ?_, ?_⟩
    · exact label.trans (trainingDataset_label _ _ _)
    · have entryEq := trainingDataset_entry train state
          ⟨index * batchSize + row.val, position⟩
      have tensorEq := congrArg Example.image entryEq
      have classifierEq := congrArg classifierImage tensorEq
      exact image.trans classifierEq

/-- Prepare both datasets, then call the existing adam experiment unchanged. -/
def adam (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (SeedCounter × Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg (AdamFamily Binary32) test.size)) :=
  let trained := trainingDataset train generators.augmentation
  retain trained.2
    (preparedAction (ModernClassifierExperiment.adam B hB cfg setting lam generators.shake)
      trained test.size test.entry
      trainName trainBatchSize testName testBatchSize testNonempty testUnique)

/-- Ordinary outcomes retain preparation state; thrown errors return no pair. -/
theorem adam_world (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    adam B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      match preparedAction (ModernClassifierExperiment.adam B hB cfg setting lam generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
      | .error error token => EST.Out.error error token
      | .ok outcome token => EST.Out.ok ((trainingDataset train generators.augmentation).2, outcome) token := by
  unfold adam
  cases returned :
      preparedAction (cfg := cfg) (State := AdamFamily Binary32)
        (ModernClassifierExperiment.adam B hB cfg setting lam generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
  | error error token =>
      have preserved := io_bind_error
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved
  | ok outcome token =>
      have preserved := io_bind_ok
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved

/-- This equivalence includes every existing Except failure without changing its contents. -/
theorem adam_return_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter)
    (outcome : Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg (AdamFamily Binary32) test.size)) :
    adam B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok (post, outcome) s' ↔
      post = (trainingDataset train generators.augmentation).2 ∧
      preparedAction (ModernClassifierExperiment.adam B hB cfg setting lam generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok outcome s' :=
  retain_return_iff _ _ s s' post outcome

theorem adam_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (error : IO.Error) :
    adam B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' ↔
      preparedAction (ModernClassifierExperiment.adam B hB cfg setting lam generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' :=
  retain_throw_iff _ _ s s' error

/-- The actual return determines the consumed transformed rows, full count,
original labels and identities, and both retained measurement outcomes. -/
theorem adam_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adam B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), measurement), trajectory)) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    post.seed = generators.augmentation.seed ∧
    post.counter = generators.augmentation.counter + 3 * train.size ∧
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok batches ∧
      trainingPass (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data (trainingDataset train generators.augmentation).1) = batches ∧
      ModernClassifierSeededSequence.adamSequence cfg lam (adamStart B hB cfg setting) generators.shake batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      next = Nat.iterate advance batches.length generators.shake ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      preparedFinalTestError testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = measurement ∧
      trajectoryLoss records = trajectory ∧
      ∀ (index : Nat) (below : index < retained.length) (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          retained[index].positions[row.val]? = some original ∧
          ((trainingDataset train generators.augmentation).1.entry original).exampleId = (train.entry original).exampleId ∧
          (retained[index].data (trainingDataset train generators.augmentation).1).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data (trainingDataset train generators.augmentation).1).images row =
            classifierImage (toTensor (trainingImage (train.entry original).image
              (rowState generators.augmentation original.val)).image) := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (adam_return_iff B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), measurement), trajectory))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨batches, prepared, trained, chronology, counter, sizes, count, measured, loss⟩ :=
    ModernClassifierExperiment.adam_success B hB cfg setting lam generators.shake
    (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
    trainName trainBatchSize testName testBatchSize
    (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
    (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next measurement trajectory actual.2
  obtain ⟨retained, pass, same, positions, labels, batchCount, total, rows⟩ :=
    transformed_pass prepared
  have stateFields := trainingDataset_counter train generators.augmentation
  refine ⟨actual.1, ?_, ?_, batches, retained, prepared, pass, same, trained,
    counter, sizes, count, positions, labels, batchCount, measured, loss, rows⟩
  · rw [actual.1]
    exact stateFields.1
  · rw [actual.1]
    exact stateFields.2

/-- Checkpoint test error and recorded trajectory-loss meaning are consequences
of this same whole-action return, not separately supplied measurement premises. -/
theorem adam_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adam B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    (∃ evaluated : ModernTop1.Evaluation test.size,
      preparedCheckpointEvaluation testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
    LossMeaning records decoded mean ∧
    AdamW.MatchedLoss.totalExamples decoded = train.size := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (adam_return_iff B hB cfg setting lam generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), .ok testError), .ok (decoded, mean)))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨⟨evaluated, checkpoint, rate⟩, meaning, denominator⟩ :=
    ModernClassifierExperiment.adam_measurements B hB cfg setting lam generators.shake
      (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName trainBatchSize testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next testError decoded mean actual.2
  have associated :
      evaluationSet (validationDataset test (trainingDataset train generators.augmentation).2).1
        (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
        (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) =
      (evaluationSet test testNonempty testUnique : AdamW.EvaluationSet testSize 10) :=
    validationDataset_evaluationSet test (trainingDataset train generators.augmentation).2 testNonempty testUnique
  refine ⟨actual.1, ⟨evaluated, ?_, ?_⟩, meaning, denominator⟩
  · exact (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream (validationDataset test (trainingDataset train generators.augmentation).2).1) evaluation cfg
        final.size final.positive final.tensors) associated).symm.trans checkpoint
  · exact rate.trans (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      AdamW.Execution.Top1FinalMeasurement.rate evaluation evaluated.prediction) associated)

/-- Prepare both datasets, then call the existing adamW experiment unchanged. -/
def adamW (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (SeedCounter × Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg (AdamWFamily Binary32) test.size)) :=
  let trained := trainingDataset train generators.augmentation
  retain trained.2
    (preparedAction (ModernClassifierExperiment.adamW B hB cfg setting generators.shake)
      trained test.size test.entry
      trainName trainBatchSize testName testBatchSize testNonempty testUnique)

/-- Ordinary outcomes retain preparation state; thrown errors return no pair. -/
theorem adamW_world (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    adamW B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      match preparedAction (ModernClassifierExperiment.adamW B hB cfg setting generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
      | .error error token => EST.Out.error error token
      | .ok outcome token => EST.Out.ok ((trainingDataset train generators.augmentation).2, outcome) token := by
  unfold adamW
  cases returned :
      preparedAction (cfg := cfg) (State := AdamWFamily Binary32)
        (ModernClassifierExperiment.adamW B hB cfg setting generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
  | error error token =>
      have preserved := io_bind_error
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved
  | ok outcome token =>
      have preserved := io_bind_ok
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved

/-- This equivalence includes every existing Except failure without changing its contents. -/
theorem adamW_return_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter)
    (outcome : Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg (AdamWFamily Binary32) test.size)) :
    adamW B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok (post, outcome) s' ↔
      post = (trainingDataset train generators.augmentation).2 ∧
      preparedAction (ModernClassifierExperiment.adamW B hB cfg setting generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok outcome s' :=
  retain_return_iff _ _ s s' post outcome

theorem adamW_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (error : IO.Error) :
    adamW B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' ↔
      preparedAction (ModernClassifierExperiment.adamW B hB cfg setting generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' :=
  retain_throw_iff _ _ s s' error

/-- The actual return determines the consumed transformed rows, full count,
original labels and identities, and both retained measurement outcomes. -/
theorem adamW_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : adamW B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), measurement), trajectory)) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    post.seed = generators.augmentation.seed ∧
    post.counter = generators.augmentation.counter + 3 * train.size ∧
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok batches ∧
      trainingPass (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data (trainingDataset train generators.augmentation).1) = batches ∧
      ModernClassifierSeededSequence.adamWSequence cfg (adamWStart B hB cfg setting) generators.shake batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      next = Nat.iterate advance batches.length generators.shake ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      preparedFinalTestError testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = measurement ∧
      trajectoryLoss records = trajectory ∧
      ∀ (index : Nat) (below : index < retained.length) (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          retained[index].positions[row.val]? = some original ∧
          ((trainingDataset train generators.augmentation).1.entry original).exampleId = (train.entry original).exampleId ∧
          (retained[index].data (trainingDataset train generators.augmentation).1).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data (trainingDataset train generators.augmentation).1).images row =
            classifierImage (toTensor (trainingImage (train.entry original).image
              (rowState generators.augmentation original.val)).image) := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (adamW_return_iff B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), measurement), trajectory))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨batches, prepared, trained, chronology, counter, sizes, count, measured, loss⟩ :=
    ModernClassifierExperiment.adamW_success B hB cfg setting generators.shake
    (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
    trainName trainBatchSize testName testBatchSize
    (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
    (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next measurement trajectory actual.2
  obtain ⟨retained, pass, same, positions, labels, batchCount, total, rows⟩ :=
    transformed_pass prepared
  have stateFields := trainingDataset_counter train generators.augmentation
  refine ⟨actual.1, ?_, ?_, batches, retained, prepared, pass, same, trained,
    counter, sizes, count, positions, labels, batchCount, measured, loss, rows⟩
  · rw [actual.1]
    exact stateFields.1
  · rw [actual.1]
    exact stateFields.2

/-- Checkpoint test error and recorded trajectory-loss meaning are consequences
of this same whole-action return, not separately supplied measurement premises. -/
theorem adamW_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : adamW B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    (∃ evaluated : ModernTop1.Evaluation test.size,
      preparedCheckpointEvaluation testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
    LossMeaning records decoded mean ∧
    AdamW.MatchedLoss.totalExamples decoded = train.size := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (adamW_return_iff B hB cfg setting generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), .ok testError), .ok (decoded, mean)))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨⟨evaluated, checkpoint, rate⟩, meaning, denominator⟩ :=
    ModernClassifierExperiment.adamW_measurements B hB cfg setting generators.shake
      (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName trainBatchSize testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next testError decoded mean actual.2
  have associated :
      evaluationSet (validationDataset test (trainingDataset train generators.augmentation).2).1
        (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
        (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) =
      (evaluationSet test testNonempty testUnique : AdamW.EvaluationSet testSize 10) :=
    validationDataset_evaluationSet test (trainingDataset train generators.augmentation).2 testNonempty testUnique
  refine ⟨actual.1, ⟨evaluated, ?_, ?_⟩, meaning, denominator⟩
  · exact (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream (validationDataset test (trainingDataset train generators.augmentation).2).1) evaluation cfg
        final.size final.positive final.tensors) associated).symm.trans checkpoint
  · exact rate.trans (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      AdamW.Execution.Top1FinalMeasurement.rate evaluation evaluated.prediction) associated)

/-- Prepare both datasets, then call the existing sgd experiment unchanged. -/
def sgd (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (SeedCounter × Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg Optim.MomentumSGD.State test.size)) :=
  let trained := trainingDataset train generators.augmentation
  retain trained.2
    (preparedAction (ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake)
      trained test.size test.entry
      trainName trainBatchSize testName testBatchSize testNonempty testUnique)

/-- Ordinary outcomes retain preparation state; thrown errors return no pair. -/
theorem sgd_world (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    sgd B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      match preparedAction (ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
      | .error error token => EST.Out.error error token
      | .ok outcome token => EST.Out.ok ((trainingDataset train generators.augmentation).2, outcome) token := by
  unfold sgd
  cases returned :
      preparedAction (cfg := cfg) (State := Optim.MomentumSGD.State)
        (ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
  | error error token =>
      have preserved := io_bind_error
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved
  | ok outcome token =>
      have preserved := io_bind_ok
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved

/-- This equivalence includes every existing Except failure without changing its contents. -/
theorem sgd_return_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter)
    (outcome : Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg Optim.MomentumSGD.State test.size)) :
    sgd B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok (post, outcome) s' ↔
      post = (trainingDataset train generators.augmentation).2 ∧
      preparedAction (ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok outcome s' :=
  retain_return_iff _ _ s s' post outcome

theorem sgd_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (error : IO.Error) :
    sgd B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' ↔
      preparedAction (ModernClassifierExperiment.sgd B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' :=
  retain_throw_iff _ _ s s' error

/-- The actual return determines the consumed transformed rows, full count,
original labels and identities, and both retained measurement outcomes. -/
theorem sgd_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgd B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), measurement), trajectory)) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    post.seed = generators.augmentation.seed ∧
    post.counter = generators.augmentation.counter + 3 * train.size ∧
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok batches ∧
      trainingPass (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data (trainingDataset train generators.augmentation).1) = batches ∧
      ModernClassifierSeededSequence.sgdSequence cfg α lam η (sgdStart B hB cfg β) generators.shake batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      next = Nat.iterate advance batches.length generators.shake ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      preparedFinalTestError testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = measurement ∧
      trajectoryLoss records = trajectory ∧
      ∀ (index : Nat) (below : index < retained.length) (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          retained[index].positions[row.val]? = some original ∧
          ((trainingDataset train generators.augmentation).1.entry original).exampleId = (train.entry original).exampleId ∧
          (retained[index].data (trainingDataset train generators.augmentation).1).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data (trainingDataset train generators.augmentation).1).images row =
            classifierImage (toTensor (trainingImage (train.entry original).image
              (rowState generators.augmentation original.val)).image) := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (sgd_return_iff B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), measurement), trajectory))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨batches, prepared, trained, chronology, counter, sizes, count, measured, loss⟩ :=
    ModernClassifierExperiment.sgd_success B hB cfg α lam η β generators.shake
    (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
    trainName trainBatchSize testName testBatchSize
    (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
    (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next measurement trajectory actual.2
  obtain ⟨retained, pass, same, positions, labels, batchCount, total, rows⟩ :=
    transformed_pass prepared
  have stateFields := trainingDataset_counter train generators.augmentation
  refine ⟨actual.1, ?_, ?_, batches, retained, prepared, pass, same, trained,
    counter, sizes, count, positions, labels, batchCount, measured, loss, rows⟩
  · rw [actual.1]
    exact stateFields.1
  · rw [actual.1]
    exact stateFields.2

/-- Checkpoint test error and recorded trajectory-loss meaning are consequences
of this same whole-action return, not separately supplied measurement premises. -/
theorem sgd_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgd B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    (∃ evaluated : ModernTop1.Evaluation test.size,
      preparedCheckpointEvaluation testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
    LossMeaning records decoded mean ∧
    AdamW.MatchedLoss.totalExamples decoded = train.size := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (sgd_return_iff B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), .ok testError), .ok (decoded, mean)))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨⟨evaluated, checkpoint, rate⟩, meaning, denominator⟩ :=
    ModernClassifierExperiment.sgd_measurements B hB cfg α lam η β generators.shake
      (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName trainBatchSize testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next testError decoded mean actual.2
  have associated :
      evaluationSet (validationDataset test (trainingDataset train generators.augmentation).2).1
        (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
        (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) =
      (evaluationSet test testNonempty testUnique : AdamW.EvaluationSet testSize 10) :=
    validationDataset_evaluationSet test (trainingDataset train generators.augmentation).2 testNonempty testUnique
  refine ⟨actual.1, ⟨evaluated, ?_, ?_⟩, meaning, denominator⟩
  · exact (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream (validationDataset test (trainingDataset train generators.augmentation).2).1) evaluation cfg
        final.size final.positive final.tensors) associated).symm.trans checkpoint
  · exact rate.trans (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      AdamW.Execution.Top1FinalMeasurement.rate evaluation evaluated.prediction) associated)

/-- Prepare both datasets, then call the existing sgdw experiment unchanged. -/
def sgdw (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) :
    IO (SeedCounter × Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg Optim.MomentumSGD.State test.size)) :=
  let trained := trainingDataset train generators.augmentation
  retain trained.2
    (preparedAction (ModernClassifierExperiment.sgdw B hB cfg α lam η β generators.shake)
      trained test.size test.entry
      trainName trainBatchSize testName testBatchSize testNonempty testUnique)

/-- Ordinary outcomes retain preparation state; thrown errors return no pair. -/
theorem sgdw_world (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test) (s : Void IO.RealWorld) :
    sgdw B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      match preparedAction (ModernClassifierExperiment.sgdw B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
      | .error error token => EST.Out.error error token
      | .ok outcome token => EST.Out.ok ((trainingDataset train generators.augmentation).2, outcome) token := by
  unfold sgdw
  cases returned :
      preparedAction (cfg := cfg) (State := Optim.MomentumSGD.State)
        (ModernClassifierExperiment.sgdw B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s with
  | error error token =>
      have preserved := io_bind_error
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved
  | ok outcome token =>
      have preserved := io_bind_ok
        (f := fun value => pure ((trainingDataset train generators.augmentation).2, value))
        returned
      exact preserved

/-- This equivalence includes every existing Except failure without changing its contents. -/
theorem sgdw_return_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter)
    (outcome : Except ModernClassifierExperiment.Failure
      (ModernClassifierExperiment.Result cfg Optim.MomentumSGD.State test.size)) :
    sgdw B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok (post, outcome) s' ↔
      post = (trainingDataset train generators.augmentation).2 ∧
      preparedAction (ModernClassifierExperiment.sgdw B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.ok outcome s' :=
  retain_return_iff _ _ s s' post outcome

theorem sgdw_throw_iff (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (error : IO.Error) :
    sgdw B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' ↔
      preparedAction (ModernClassifierExperiment.sgdw B hB cfg α lam η β generators.shake)
        (trainingDataset train generators.augmentation) test.size test.entry
        trainName trainBatchSize testName testBatchSize testNonempty testUnique s = EST.Out.error error s' :=
  retain_throw_iff _ _ s s' error

/-- The actual return determines the consumed transformed rows, full count,
original labels and identities, and both retained measurement outcomes. -/
theorem sgdw_success (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (measurement : Except (MeasurementFailure test.size) ℚ)
    (trajectory : Except ModernClassifierTrajectoryLoss.Failure
      (List AdamW.MatchedLoss.BatchLoss × ℚ))
    (returned : sgdw B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), measurement), trajectory)) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    post.seed = generators.augmentation.seed ∧
    post.counter = generators.augmentation.counter + 3 * train.size ∧
    ∃ (batches : List DataBatch) (retained : List (TrainingBatch train.size)),
      trainingBatches (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok batches ∧
      trainingPass (trainingDataset train generators.augmentation).1 trainName trainBatchSize = .ok retained ∧
      retained.map (TrainingBatch.data (trainingDataset train generators.augmentation).1) = batches ∧
      ModernClassifierSeededSequence.sgdwSequence cfg α lam η (sgdwStart B hB cfg β) generators.shake batches s =
        EST.Out.ok (.ok ((records, final), next)) s' ∧
      next = Nat.iterate advance batches.length generators.shake ∧
      records.map StepRecord.size = batches.map DataBatch.size ∧
      (records.map StepRecord.size).sum = train.size ∧
      (retained.map (fun batch => batch.positions.toList)).flatten = List.finRange train.size ∧
      (batches.map (fun batch => List.ofFn batch.labels)).flatten =
        List.ofFn (fun position : Fin train.size => (train.entry position).label) ∧
      batches.length = (train.size + trainBatchSize - 1) / trainBatchSize ∧
      preparedFinalTestError testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = measurement ∧
      trajectoryLoss records = trajectory ∧
      ∀ (index : Nat) (below : index < retained.length) (row : Fin retained[index].entries.size),
        ∃ position : index * trainBatchSize + row.val < train.size,
          let original : Fin train.size := ⟨index * trainBatchSize + row.val, position⟩
          retained[index].positions[row.val]? = some original ∧
          ((trainingDataset train generators.augmentation).1.entry original).exampleId = (train.entry original).exampleId ∧
          (retained[index].data (trainingDataset train generators.augmentation).1).labels row = (train.entry original).label ∧
          Tensor.unstack (retained[index].data (trainingDataset train generators.augmentation).1).images row =
            classifierImage (toTensor (trainingImage (train.entry original).image
              (rowState generators.augmentation original.val)).image) := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (sgdw_return_iff B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), measurement), trajectory))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨batches, prepared, trained, chronology, counter, sizes, count, measured, loss⟩ :=
    ModernClassifierExperiment.sgdw_success B hB cfg α lam η β generators.shake
    (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
    trainName trainBatchSize testName testBatchSize
    (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
    (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next measurement trajectory actual.2
  obtain ⟨retained, pass, same, positions, labels, batchCount, total, rows⟩ :=
    transformed_pass prepared
  have stateFields := trainingDataset_counter train generators.augmentation
  refine ⟨actual.1, ?_, ?_, batches, retained, prepared, pass, same, trained,
    counter, sizes, count, positions, labels, batchCount, measured, loss, rows⟩
  · rw [actual.1]
    exact stateFields.1
  · rw [actual.1]
    exact stateFields.2

/-- Checkpoint test error and recorded trajectory-loss meaning are consequences
of this same whole-action return, not separately supplied measurement premises. -/
theorem sgdw_measurements (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (α lam η β : Binary32) (generators : GeneratorInputs) (train test : Dataset)
    (trainName : String) (trainBatchSize : Nat) (testName : String) (testBatchSize : Nat)
    (testNonempty : 0 < test.size) (testUnique : UniqueIds test)
    (s s' : Void IO.RealWorld) (post : SeedCounter) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter)
    (testError : ℚ) (decoded : List AdamW.MatchedLoss.BatchLoss) (mean : ℚ)
    (returned : sgdw B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique s =
      EST.Out.ok (post, .ok ((((records, final), next), .ok testError), .ok (decoded, mean))) s') :
    post = (trainingDataset train generators.augmentation).2 ∧
    (∃ evaluated : ModernTop1.Evaluation test.size,
      preparedCheckpointEvaluation testName testBatchSize test.size test.entry
        (trainingDataset train generators.augmentation).2 testNonempty testUnique final = .ok evaluated ∧
      testError = AdamW.Execution.Top1FinalMeasurement.rate
        (evaluationSet test testNonempty testUnique) evaluated.prediction) ∧
    LossMeaning records decoded mean ∧
    AdamW.MatchedLoss.totalExamples decoded = train.size := by
  rcases test with ⟨testSize, testEntry⟩
  let test : Dataset := ⟨testSize, testEntry⟩
  have actual := (sgdw_return_iff B hB cfg α lam η β generators train test trainName trainBatchSize testName testBatchSize testNonempty testUnique
    s s' post (.ok ((((records, final), next), .ok testError), .ok (decoded, mean)))).1 returned
  dsimp only [preparedAction] at actual
  obtain ⟨⟨evaluated, checkpoint, rate⟩, meaning, denominator⟩ :=
    ModernClassifierExperiment.sgdw_measurements B hB cfg α lam η β generators.shake
      (trainingDataset train generators.augmentation).1 (validationDataset test (trainingDataset train generators.augmentation).2).1
      trainName trainBatchSize testName testBatchSize
      (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
      (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique)
      s s' records final next testError decoded mean actual.2
  have associated :
      evaluationSet (validationDataset test (trainingDataset train generators.augmentation).2).1
        (validationNonempty test (trainingDataset train generators.augmentation).2 testNonempty)
        (validationDataset_unique test (trainingDataset train generators.augmentation).2 testUnique) =
      (evaluationSet test testNonempty testUnique : AdamW.EvaluationSet testSize 10) :=
    validationDataset_evaluationSet test (trainingDataset train generators.augmentation).2 testNonempty testUnique
  refine ⟨actual.1, ⟨evaluated, ?_, ?_⟩, meaning, denominator⟩
  · exact (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      ModernClassifierMeasurement.checkpointEvaluation testName testBatchSize
        (stream (validationDataset test (trainingDataset train generators.augmentation).2).1) evaluation cfg
        final.size final.positive final.tensors) associated).symm.trans checkpoint
  · exact rate.trans (congrArg (fun evaluation : AdamW.EvaluationSet testSize 10 =>
      AdamW.Execution.Top1FinalMeasurement.rate evaluation evaluated.prediction) associated)

end ModernClassifierPreprocessedExperiment
