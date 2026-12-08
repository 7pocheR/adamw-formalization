import ModernClassifierContinuation
import ModernClassifierPreprocessing
import ModernClassifierShuffle
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Rounding.Runtime
import FloatLib.Floats.Formats.BinaryInterchange.Configured.Transcendentals

/-!
Finite scheduled Adam/AdamW training, with fresh augmentation followed by the
library shuffle on every pass. The supplied typed datasets, loaded settings,
initializer configuration and three generator mechanisms identify this modern
computation. Whole-return consequences do not assert realized execution,
historical experiment identity, cosine accuracy, or a performance comparison.
-/

namespace ModernClassifierScheduledExperiment

open Spec TorchLean
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch (io_bind_ok io_bind_error)
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch)
open ModernClassifierLabelledData (Dataset UniqueIds stream evaluationSet)
open ModernClassifierTrainedMeasurement
open ModernClassifierTrajectoryLoss (trajectoryLoss LossMeaning)

namespace Scalar

open FloatLib.Floats.ExecFloat (Binary)

def word (value : Binary32) : Nat := Binary.toNatBits value
def one : Binary32 := Binary.ofNatBits 0x3f800000
def half : Binary32 := Binary.ofNatBits 0x3f000000
def pi : Binary32 := Binary.ofNatBits 0x40490fdb
def castNat (value : Nat) : Binary32 := @Nat.cast Binary32 Context.toNatCast value
def add (left right : Binary32) : Binary32 :=
  Binary.addWithRounding left right .nearestEven
def mul (left right : Binary32) : Binary32 :=
  Binary.mulWithRounding left right .nearestEven
def div (left right : Binary32) : Binary32 :=
  Binary.divWithRounding left right .nearestEven

/-- Decoding rejects all nonfinite words before the rational comparison. -/
def nonnegative (value : Binary32) : Bool :=
  match Binary.toRat? value with
  | none => false
  | some q => decide (0 ≤ q)

def unitInterval (value : Binary32) : Bool :=
  match Binary.toRat? value with
  | none => false
  | some q => decide (0 ≤ q ∧ q ≤ 1)

theorem nonnegative_iff (value : Binary32) :
    nonnegative value = true ↔ ∃ q, Binary.toRat? value = some q ∧ 0 ≤ q := by
  cases h : Binary.toRat? value <;> simp [nonnegative, h]

theorem unitInterval_iff (value : Binary32) :
    unitInterval value = true ↔ ∃ q, Binary.toRat? value = some q ∧ 0 ≤ q ∧ q ≤ 1 := by
  cases h : Binary.toRat? value <;> simp [unitInterval, h]

def phase (total index : Nat) : Binary32 := div (castNat (index + 1)) (castNat total)
def angle (total index : Nat) : Binary32 := mul pi (phase total index)
def multiplier (cosine : Binary32) : Binary32 := mul half (add one cosine)
def rate (base cosine : Binary32) : Binary32 := mul (multiplier cosine) base

inductive Failure where
  | domain (total index : Nat)
  | base (word : Nat)
  | primitive (phaseWord angleWord : Nat)
      (original : FloatLib.Floats.Formats.BinaryInterchange.Model.Transcendentals.TrigReductionError)
  | multiplier (phaseWord angleWord cosineWord multiplierWord : Nat)
  | rate (baseWord multiplierWord rateWord : Nat)

/-- Only the actual checked primitive return constructs a sample. Proof fields
are erased; they make no real-cosine or cast-exactness assertion. -/
structure Sample (total index : Nat) (base : Binary32) where
  bounded : index < total
  totalBound : total ≤ 2 ^ 24
  sine : Binary32
  cosine : Binary32
  primitive : Binary.sinCosResult (angle total index) = .ok (sine, cosine)
  baseChecked : nonnegative base = true
  multiplierChecked : unitInterval (multiplier cosine) = true
  rateChecked : nonnegative (rate base cosine) = true

def Sample.index {total index : Nat} {base : Binary32}
    (sample : Sample total index base) : Fin total := ⟨index, sample.bounded⟩

def Sample.rate {total index : Nat} {base : Binary32}
    (sample : Sample total index base) : Binary32 := Scalar.rate base sample.cosine

/-- The fixed operation order: two separate casts, division, pi product,
checked sine/cosine, one plus cosine, half product, immutable-base product. -/
def sample (total index : Nat) (base : Binary32) :
    Except Failure (Sample total index base) :=
  if hd : index < total ∧ total ≤ 2 ^ 24 then
    if hb : nonnegative base = true then
      match ht : Binary.sinCosResult (angle total index) with
      | .error original =>
          .error (.primitive (word (phase total index)) (word (angle total index)) original)
      | .ok pair =>
          if he : unitInterval (multiplier pair.2) = true then
            if hr : nonnegative (rate base pair.2) = true then
              .ok ⟨hd.1, hd.2, pair.1, pair.2, ht, hb, he, hr⟩
            else .error (.rate (word base) (word (multiplier pair.2)) (word (rate base pair.2)))
          else .error (.multiplier (word (phase total index)) (word (angle total index))
            (word pair.2) (word (multiplier pair.2)))
    else .error (.base (word base))
  else .error (.domain total index)

theorem Sample.meaning {total index : Nat} {base : Binary32}
    (value : Sample total index base) :
    value.index.val = index ∧ index < total ∧ total ≤ 2 ^ 24 ∧
      Binary.sinCosResult (mul pi (div (castNat (index + 1)) (castNat total))) =
        .ok (value.sine, value.cosine) ∧
      value.rate = mul (mul half (add one value.cosine)) base ∧
      (∃ q, Binary.toRat? base = some q ∧ 0 ≤ q) ∧
      (∃ q, Binary.toRat? (multiplier value.cosine) = some q ∧ 0 ≤ q ∧ q ≤ 1) ∧
      (∃ q, Binary.toRat? value.rate = some q ∧ 0 ≤ q) :=
  ⟨rfl, value.bounded, value.totalBound, value.primitive, rfl,
    (nonnegative_iff base).1 value.baseChecked,
    (unitInterval_iff _).1 value.multiplierChecked,
    (nonnegative_iff _).1 value.rateChecked⟩

end Scalar

structure Protocol where
  passes : Nat
  trainBatchSize : Nat
  testBatchSize : Nat
  trainName : String
  testName : String

def Protocol.batches (protocol : Protocol) (size : Nat) : Nat :=
  (size + protocol.trainBatchSize - 1) / protocol.trainBatchSize

def Protocol.updates (protocol : Protocol) (size : Nat) : Nat :=
  protocol.passes * protocol.batches size

def Protocol.Valid (protocol : Protocol) (size : Nat) : Prop :=
  0 < protocol.passes ∧ 0 < size ∧ 0 < protocol.trainBatchSize ∧
    0 < protocol.updates size ∧ protocol.updates size ≤ 2 ^ 24

instance (protocol : Protocol) (size : Nat) : Decidable (protocol.Valid size) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

inductive ConfigurationFailure where
  | domain (passes size batchSize updates : Nat)
  | baseRate (word : Nat)

/-- These are the existing generator states, not interchangeable streams. -/
structure Generators where
  augmentation : SeedCounter
  shuffle : Nat
  shake : SeedCounter

inductive StepFailure where
  | schedule (original : Scalar.Failure)
  | batch (original : ModernClassifierTrainingBatch.BatchFailure)
  | io (original : IO.Error)

/-- Annotate the actual action at the boundary where its index is still known.
This is the pinned EST catch operation, preserving its returned world token. -/
private def captureBatch {α : Type}
    (action : IO (Except ModernClassifierTrainingBatch.BatchFailure α)) :
    IO (Except StepFailure α) := fun world =>
  match action world with
  | .error original next => .ok (.error (.io original)) next
  | .ok (.error original) next => .ok (.error (.batch original)) next
  | .ok (.ok value) next => .ok (.ok value) next

private theorem captureBatch_success {α : Type}
    (action : IO (Except ModernClassifierTrainingBatch.BatchFailure α))
    (world next : Void IO.RealWorld) (value : α) :
    captureBatch action world = .ok (.ok value) next ↔
      action world = .ok (.ok value) next := by
  cases h : action world with
  | error error token => simp [captureBatch, h]
  | ok result token => cases result <;> simp [captureBatch, h]

theorem captureBatch_io {α : Type}
    (action : IO (Except ModernClassifierTrainingBatch.BatchFailure α))
    (world next : Void IO.RealWorld) (error : IO.Error) :
    captureBatch action world = .ok (.error (.io error)) next ↔
      action world = .error error next := by
  cases h : action world with
  | error error token => simp [captureBatch, h]
  | ok result token => cases result <;> simp [captureBatch, h]

abbrev IndexedBatch := Nat × BatchInput SeedCounter

private def scheduledStep {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (setRate : Binary32 → TrainingState cfg State → TrainingState cfg State)
    (total : Nat) (base : Binary32) (current : TrainingState cfg State)
    (input : IndexedBatch) : IO (Except StepFailure (StepRecord × TrainingState cfg State)) :=
  match Scalar.sample total input.1 base with
  | .error original => pure (.error (.schedule original))
  | .ok sample => captureBatch (batchStep optimize action (setRate sample.rate current) input.2)

def adamStep (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (total : Nat) (base : Binary32) :=
  scheduledStep (adamOptimize cfg lam) (adamAction cfg lam)
    ModernClassifierContinuation.adamSetRate total base

def adamWStep (cfg : ModernShakeClassifier.ClassifierConfig)
    (total : Nat) (base : Binary32) :=
  scheduledStep (adamWOptimize cfg) (adamWAction cfg)
    ModernClassifierContinuation.adamWSetRate total base

private theorem scheduledStep_success {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (setRate : Binary32 → TrainingState cfg State → TrainingState cfg State)
    (total : Nat) (base : Binary32) (current : TrainingState cfg State)
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg State) :
    scheduledStep optimize action setRate total base current input world =
        .ok (.ok (record, next)) nextWorld ↔
      ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep optimize action (setRate sample.rate current) input.2 world =
          .ok (.ok (record, next)) nextWorld := by
  cases hs : Scalar.sample total input.1 base with
  | error failure =>
      constructor
      · intro returned
        simp only [scheduledStep, hs] at returned
        change (EST.Out.ok (Except.error (StepFailure.schedule failure)) world :
          EST.Out IO.Error IO.RealWorld
            (Except StepFailure (StepRecord × TrainingState cfg State))) =
          EST.Out.ok (Except.ok (record, next)) nextWorld at returned
        cases returned
      · rintro ⟨sample, sampled, _⟩
        have impossible : (Except.error failure :
            Except Scalar.Failure (Scalar.Sample total input.1 base)) = Except.ok sample := by
          simpa only [hs] using sampled
        cases impossible
  | ok sample => simp [scheduledStep, hs, captureBatch_success]

theorem adamStep_success (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamFamily Binary32)) :
    adamStep cfg lam total base current input world = .ok (.ok (record, next)) nextWorld ↔
      ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamOptimize cfg lam) (adamAction cfg lam)
          (ModernClassifierContinuation.adamSetRate sample.rate current) input.2 world =
            .ok (.ok (record, next)) nextWorld :=
  scheduledStep_success _ _ _ _ _ _ _ _ _ _ _

theorem adamWStep_success (cfg : ModernShakeClassifier.ClassifierConfig)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamWFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamWFamily Binary32)) :
    adamWStep cfg total base current input world = .ok (.ok (record, next)) nextWorld ↔
      ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamWOptimize cfg) (adamWAction cfg)
          (ModernClassifierContinuation.adamWSetRate sample.rate current) input.2 world =
            .ok (.ok (record, next)) nextWorld :=
  scheduledStep_success _ _ _ _ _ _ _ _ _ _ _

/-- Enumeration is in prepared order, with a natural global offset. Every
successful scalar sample subsequently supplies the corresponding Fin total. -/
def indexedInputs (offset : Nat) (inputs : List (BatchInput SeedCounter)) : List IndexedBatch :=
  inputs.zipIdx offset |>.map fun pair => (pair.2, pair.1)

theorem indexedInputs_data (offset : Nat) (inputs : List (BatchInput SeedCounter)) :
    (indexedInputs offset inputs).map (fun pair => pair.2.size) =
      inputs.map BatchInput.size := by
  induction inputs generalizing offset with
  | nil => rfl
  | cons input rest ih => simpa [indexedInputs] using congrArg (input.size :: ·) (ih (offset + 1))

private theorem scheduledStep_size {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (setRate : Binary32 → TrainingState cfg State → TrainingState cfg State)
    (total : Nat) (base : Binary32) (current : TrainingState cfg State)
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg State)
    (returned : scheduledStep optimize action setRate total base current input world =
      .ok (.ok (record, next)) nextWorld) : record.size = input.2.size := by
  obtain ⟨sample, _, stepped⟩ :=
    (scheduledStep_success optimize action setRate total base current input world nextWorld
      record next).1 returned
  obtain ⟨batch, _, same, _⟩ :=
    (batchStep_ok_iff optimize action (setRate sample.rate current) input.2
      world nextWorld record next).1 stepped
  exact congrArg StepRecord.size same

private theorem trace_sizes {Carried : Type}
    {step : Carried → IndexedBatch → IO (Except StepFailure (StepRecord × Carried))}
    (size : ∀ current input world nextWorld record next,
      step current input world = .ok (.ok (record, next)) nextWorld → record.size = input.2.size)
    {current final : Carried} {inputs : List IndexedBatch} {records : List StepRecord}
    {world nextWorld : Void IO.RealWorld}
    (trace : SequenceTrace step current inputs world records final nextWorld) :
    records.map StepRecord.size = inputs.map (fun input => input.2.size) := by
  induction trace with
  | nil => rfl
  | cons returned tail ih =>
      simp only [List.map_cons, size _ _ _ _ _ _ returned, ih]

/-- The three existing state mechanisms are kept alongside the existing model state. -/
abbrev Carried (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) :=
  TrainingState cfg State × Generators

/-- Scalar losses and original positions, but no saved full checkpoint. -/
structure PassRecord (testSize : Nat) where
  pass : Nat
  firstUpdate : Nat
  positions : List Nat
  records : List StepRecord
  before : Generators
  after : Generators
  test : Except (ModernClassifierMeasurement.MeasurementFailure testSize) Rat
  trajectory : Except ModernClassifierTrajectoryLoss.Failure (List AdamW.MatchedLoss.BatchLoss × Rat)

inductive PassFailure where
  | preparation (augmentationAfter : SeedCounter)
      (original : ModernClassifierLabelledData.BatchFailure)
  | steps (augmentationAfter : SeedCounter) (shuffleAfter : Nat) (positions : List Nat)
      (original : SequenceFailure StepFailure)

structure Stop where
  pass : Nat
  failure : PassFailure

/-- On a stop, lastComplete is the entry state of the incomplete pass, not
a purported post-failure state. No partial pass is counted as complete. -/
structure RunResult (Carried : Type) (testSize : Nat) where
  completed : List (PassRecord testSize)
  lastComplete : Carried
  stopped : Option Stop

def RunResult.prepend {Carried : Type} {testSize : Nat}
    (record : PassRecord testSize) (result : RunResult Carried testSize) :
    RunResult Carried testSize := { result with completed := record :: result.completed }

def originalPositions {data : Dataset} (prepared : ModernClassifierShuffle.PreparedPass data) :
    List Nat :=
  ((prepared.batches.map fun batch => batch.positions.toList).flatten).map Fin.val

def nextGenerators {data : Dataset} (before : Generators) (augmentationAfter : SeedCounter)
    (prepared : ModernClassifierShuffle.PreparedPass data) : Generators :=
  ⟨augmentationAfter, prepared.nextLoader.seed,
    Nat.iterate advance prepared.data.length before.shake⟩

/-- Validation normalizes the original test inputs and consumes no augmentation
requests. The evaluator receives precisely the returned training checkpoint. -/
def testAt {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (protocol : Protocol) (test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (augmentation : SeedCounter) (checkpoint : TrainingState cfg State) :
    Except (ModernClassifierMeasurement.MeasurementFailure test.size) Rat := by
  let evaluate (data : Dataset) (positive : 0 < data.size)
      (identities : UniqueIds data) :
      Except (ModernClassifierMeasurement.MeasurementFailure data.size) Rat :=
    finalTestError (τ := [10]) (cfg := cfg) (State := State)
      protocol.testName protocol.testBatchSize (stream data)
      (evaluationSet data positive identities) checkpoint
  let normalized : Dataset :=
    (ModernClassifierPreprocessing.validationDataset test augmentation).1
  have sameSize : normalized.size = test.size :=
    ModernClassifierPreprocessing.validationDataset_size test augmentation
  have positive : 0 < normalized.size :=
    Nat.lt_of_lt_of_eq (k := normalized.size) nonempty sameSize.symm
  have identities : UniqueIds normalized :=
    ModernClassifierPreprocessing.validationDataset_unique test augmentation unique
  let outcome : Except (ModernClassifierMeasurement.MeasurementFailure normalized.size) Rat :=
    evaluate normalized positive identities
  exact cast (congrArg
    (fun size => Except (ModernClassifierMeasurement.MeasurementFailure size) Rat)
    sameSize) outcome

def measuredRecord {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (protocol : Protocol) (test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass firstUpdate : Nat) (positions : List Nat) (before after : Generators)
    (records : List StepRecord) (checkpoint : TrainingState cfg State) : PassRecord test.size :=
  ⟨pass, firstUpdate, positions, records, before, after,
    testAt protocol test nonempty unique after.augmentation checkpoint, trajectoryLoss records⟩

section Pass

variable {cfg : ModernShakeClassifier.ClassifierConfig}
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

private def runPass
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) :
    IO (Except PassFailure (PassRecord test.size × Carried cfg State)) :=
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  match ModernClassifierShuffle.prepare augmented.1 protocol.trainName
      protocol.trainBatchSize current.2.shuffle with
  | .error original => pure (.error (.preparation augmented.2 original))
  | .ok prepared =>
      let offset := pass * protocol.batches train.size
      let inputs := indexedInputs offset
        (ModernClassifierSeededSequence.prepare current.2.shake prepared.data)
      let after := nextGenerators current.2 augmented.2 prepared
      runFrom step 0 current.1 inputs >>= fun outcome => pure (match outcome with
        | .error original =>
            .error (.steps augmented.2 prepared.nextLoader.seed (originalPositions prepared) original)
        | .ok trained =>
            .ok (measuredRecord protocol test nonempty unique pass offset
              (originalPositions prepared) current.2 after trained.1 trained.2, (trained.2, after)))

/-- Expanded pass semantics: actual augmentation and shuffle, chronological
batch calls, and measurements projected from the same returned training pair. -/
def PassSuccess
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) (world : Void IO.RealWorld)
    (record : PassRecord test.size) (next : Carried cfg State) (nextWorld : Void IO.RealWorld) : Prop :=
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  ∃ prepared : ModernClassifierShuffle.PreparedPass augmented.1,
    ModernClassifierShuffle.prepare augmented.1 protocol.trainName
      protocol.trainBatchSize current.2.shuffle = .ok prepared ∧
    SequenceTrace step current.1
      (indexedInputs (pass * protocol.batches train.size)
        (ModernClassifierSeededSequence.prepare current.2.shake prepared.data))
      world record.records next.1 nextWorld ∧
    next.2 = nextGenerators current.2 augmented.2 prepared ∧
    record = measuredRecord protocol test nonempty unique pass (pass * protocol.batches train.size)
      (originalPositions prepared) current.2 next.2 record.records next.1

private theorem runPass_success
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) (world nextWorld : Void IO.RealWorld)
    (record : PassRecord test.size) (next : Carried cfg State)
    (returned : runPass step protocol train test nonempty unique pass current world =
      .ok (.ok (record, next)) nextWorld) :
    PassSuccess step protocol train test nonempty unique pass current world record next nextWorld := by
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  cases hp : ModernClassifierShuffle.prepare augmented.1 protocol.trainName
      protocol.trainBatchSize current.2.shuffle with
  | error failure =>
      dsimp only [augmented] at hp
      simp only [runPass, hp] at returned
      cases returned
  | ok prepared =>
      let inputs := indexedInputs (pass * protocol.batches train.size)
        (ModernClassifierSeededSequence.prepare current.2.shake prepared.data)
      let after := nextGenerators current.2 augmented.2 prepared
      dsimp only [augmented] at hp
      simp only [runPass, hp] at returned
      change (runFrom step 0 current.1 inputs >>= _) world = _ at returned
      cases hr : runFrom step 0 current.1 inputs world with
      | error error token =>
          rw [io_bind_error hr] at returned
          cases returned
      | ok result token =>
          rw [io_bind_ok hr] at returned
          cases result with
          | error failure => cases returned
          | ok trained =>
              rcases trained with ⟨records, final⟩
              change (EST.Out.ok (Except.ok (measuredRecord protocol test nonempty unique pass
                (pass * protocol.batches train.size) (originalPositions prepared)
                current.2 after records final, (final, after))) token :
                  EST.Out IO.Error IO.RealWorld
                    (Except PassFailure (PassRecord test.size × Carried cfg State))) =
                EST.Out.ok (Except.ok (record, next)) nextWorld at returned
              injection returned with hvalue hworld
              have pair := Except.ok.inj hvalue
              have hrecord : measuredRecord protocol test nonempty unique pass
                  (pass * protocol.batches train.size) (originalPositions prepared)
                  current.2 after records final = record := congrArg Prod.fst pair
              have hnext : (final, after) = next := congrArg Prod.snd pair
              subst record
              subst next
              subst nextWorld
              exact ⟨prepared, hp, (runFrom_ok_iff step 0 current.1 inputs world token
                records final).1 hr, rfl, rfl⟩

end Pass

def adamPass (cfg : ModernShakeClassifier.ClassifierConfig) (lam base : Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test) :=
  runPass (adamStep cfg lam (protocol.updates train.size) base)
    protocol train test nonempty unique

def adamWPass (cfg : ModernShakeClassifier.ClassifierConfig) (base : Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test) :=
  runPass (adamWStep cfg (protocol.updates train.size) base)
    protocol train test nonempty unique

section Iteration

variable {Carried : Type} {testSize : Nat}

/-- A private finite outer loop. The existing runFrom remains the batch loop. -/
private def passes
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))) :
    Nat → Nat → Carried → IO (RunResult Carried testSize)
  | _, 0, current => pure ⟨[], current, none⟩
  | index, remaining + 1, current => fun world =>
      match step index current world with
      | .error error nextWorld => .error error nextWorld
      | .ok (.error failure) nextWorld =>
          .ok ⟨[], current, some ⟨index, failure⟩⟩ nextWorld
      | .ok (.ok (record, next)) nextWorld =>
          match passes step (index + 1) remaining next nextWorld with
          | .error error finalWorld => .error error finalWorld
          | .ok result finalWorld => .ok (result.prepend record) finalWorld

/-- The actual outer chronology, including a terminal failed pass. -/
inductive RunTrace
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))) :
    Nat → Nat → Carried → Void IO.RealWorld → RunResult Carried testSize → Void IO.RealWorld → Prop
  | nil (index : Nat) (current : Carried) (world : Void IO.RealWorld) :
      RunTrace step index 0 current world ⟨[], current, none⟩ world
  | stop {index remaining : Nat} {current : Carried} {world nextWorld : Void IO.RealWorld}
      {failure : PassFailure} :
      step index current world = .ok (.error failure) nextWorld →
      RunTrace step index (remaining + 1) current world
        ⟨[], current, some ⟨index, failure⟩⟩ nextWorld
  | cons {index remaining : Nat} {current next : Carried}
      {world middleWorld finalWorld : Void IO.RealWorld} {record : PassRecord testSize}
      {tail : RunResult Carried testSize} :
      step index current world = .ok (.ok (record, next)) middleWorld →
      RunTrace step (index + 1) remaining next middleWorld tail finalWorld →
      RunTrace step index (remaining + 1) current world (tail.prepend record) finalWorld

private theorem passes_trace
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried)))
    (remaining : Nat) : ∀ index current world finalWorld result,
    passes step index remaining current world = .ok result finalWorld →
      RunTrace step index remaining current world result finalWorld := by
  induction remaining with
  | zero =>
      intro index current world finalWorld result returned
      change EST.Out.ok (⟨[], current, none⟩ : RunResult Carried testSize) world = _ at returned
      injection returned with hresult hworld
      subst result
      subst finalWorld
      exact .nil _ _ _
  | succ remaining ih =>
      intro index current world finalWorld result returned
      cases hs : step index current world with
      | error error token => simp only [passes, hs] at returned; cases returned
      | ok outcome token =>
          cases outcome with
          | error failure =>
              simp only [passes, hs] at returned
              injection returned with hresult hworld
              subst result
              subst finalWorld
              exact .stop hs
          | ok produced =>
              rcases produced with ⟨record, next⟩
              cases ht : passes step (index + 1) remaining next token with
              | error error final => simp only [passes, hs, ht] at returned; cases returned
              | ok tail final =>
                  simp only [passes, hs, ht] at returned
                  injection returned with hresult hworld
                  subst result
                  subst finalWorld
                  exact .cons hs (ih (index + 1) next token final tail ht)

theorem RunTrace.member
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld)
    (record : PassRecord testSize) (member : record ∈ result.completed) :
    ∃ pass before after start finish,
      step pass before start = .ok (.ok (record, after)) finish := by
  induction trace with
  | nil => cases member
  | stop => cases member
  | @cons index remaining current next world middle final head tail returned rest ih =>
      change record ∈ head :: tail.completed at member
      rcases List.mem_cons.mp member with same | later
      · subst record
        exact ⟨index, current, next, world, middle, returned⟩
      · exact ih later

end Iteration

private def startRun {Carried : Type} {testSize : Nat}
    (protocol : Protocol) (trainSize : Nat) (base : Binary32)
    (initial : (0 < protocol.trainBatchSize) → Carried)
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))) :
    IO (Except ConfigurationFailure (RunResult Carried testSize)) :=
  if valid : protocol.Valid trainSize then
    if Scalar.nonnegative base = true then
      passes step 0 protocol.passes (initial valid.2.2.1) >>= fun result => pure (.ok result)
    else pure (.error (.baseRate (Scalar.word base)))
  else pure (.error (.domain protocol.passes trainSize protocol.trainBatchSize
    (protocol.updates trainSize)))

def adam (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators) :
    IO (Except ConfigurationFailure (RunResult (Carried cfg (AdamFamily Binary32)) test.size)) :=
  startRun protocol train.size setting.learningRate
    (fun positive => (adamStart protocol.trainBatchSize positive cfg setting, generators))
    (adamPass cfg lam setting.learningRate protocol train test nonempty unique)

def adamW (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) :
    IO (Except ConfigurationFailure (RunResult (Carried cfg (AdamWFamily Binary32)) test.size)) :=
  startRun protocol train.size setting.learningRate
    (fun positive => (adamWStart protocol.trainBatchSize positive cfg setting, generators))
    (adamWPass cfg setting.learningRate protocol train test nonempty unique)

private theorem startRun_trace {Carried : Type} {testSize : Nat}
    (protocol : Protocol) (trainSize : Nat) (base : Binary32)
    (initial : (0 < protocol.trainBatchSize) → Carried)
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried)))
    (world finalWorld : Void IO.RealWorld) (result : RunResult Carried testSize)
    (returned : startRun protocol trainSize base initial step world =
      .ok (.ok result) finalWorld) :
    ∃ valid : protocol.Valid trainSize, Scalar.nonnegative base = true ∧
      RunTrace step 0 protocol.passes (initial valid.2.2.1) world result finalWorld := by
  by_cases valid : protocol.Valid trainSize
  · by_cases baseOK : Scalar.nonnegative base = true
    · simp only [startRun, dif_pos valid, if_pos baseOK] at returned
      cases hr : passes step 0 protocol.passes (initial valid.2.2.1) world with
      | error error token => rw [io_bind_error hr] at returned; cases returned
      | ok actual token =>
          rw [io_bind_ok hr] at returned
          change (EST.Out.ok (Except.ok actual) token :
            EST.Out IO.Error IO.RealWorld
              (Except ConfigurationFailure (RunResult Carried testSize))) =
            EST.Out.ok (Except.ok result) finalWorld at returned
          injection returned with hvalue hworld
          have same := Except.ok.inj hvalue
          subst result
          subst finalWorld
          exact ⟨valid, baseOK, passes_trace step protocol.passes 0
            (initial valid.2.2.1) world token actual hr⟩
    · simp only [startRun, dif_pos valid, if_neg baseOK] at returned
      cases returned
  · simp only [startRun, dif_neg valid] at returned
    cases returned

/-- One whole concrete return supplies the continued chronology. There is one
initializer, outside both loops, and the base word is the original setting. -/
theorem adam_return (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamFamily Binary32)) test.size)
    (returned : adam cfg setting lam protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) :
    ∃ valid : protocol.Valid train.size, Scalar.nonnegative setting.learningRate = true ∧
      RunTrace (adamPass cfg lam setting.learningRate protocol train test nonempty unique)
        0 protocol.passes (adamStart protocol.trainBatchSize valid.2.2.1 cfg setting, generators)
        world result finalWorld :=
  startRun_trace _ _ _ _ _ _ _ _ returned

theorem adamW_return (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) :
    ∃ valid : protocol.Valid train.size, Scalar.nonnegative setting.learningRate = true ∧
      RunTrace (adamWPass cfg setting.learningRate protocol train test nonempty unique)
        0 protocol.passes (adamWStart protocol.trainBatchSize valid.2.2.1 cfg setting, generators)
        world result finalWorld :=
  startRun_trace _ _ _ _ _ _ _ _ returned

section Consequences

variable {cfg : ModernShakeClassifier.ClassifierConfig}
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

/-- All pass quantities are derived from the same prepared batches and returned
checkpoint. In particular, no earlier pass contributes to this denominator. -/
theorem PassSuccess.quantities
    {step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State))}
    (size : ∀ current input world nextWorld record next,
      step current input world = .ok (.ok (record, next)) nextWorld → record.size = input.2.size)
    {protocol : Protocol} {train test : Dataset} {nonempty : 0 < test.size} {unique : UniqueIds test}
    {pass : Nat} {current next : Carried cfg State} {world nextWorld : Void IO.RealWorld}
    {record : PassRecord test.size}
    (success : PassSuccess step protocol train test nonempty unique pass current world
      record next nextWorld) :
    record.pass = pass ∧ record.firstUpdate = pass * protocol.batches train.size ∧
      record.before = current.2 ∧ record.after = next.2 ∧
      record.test = testAt protocol test nonempty unique next.2.augmentation next.1 ∧
      record.trajectory = trajectoryLoss record.records ∧
      record.records.length = protocol.batches train.size ∧
      (record.records.map StepRecord.size).sum = train.size ∧
      next.2.augmentation =
        (ModernClassifierPreprocessing.trainingDataset train current.2.augmentation).2 ∧
      next.2.shuffle = Nat.iterate ModernClassifierShuffle.next train.size current.2.shuffle ∧
      next.2.shake = Nat.iterate advance (protocol.batches train.size) current.2.shake ∧
      record.positions.Perm ((List.finRange train.size).map Fin.val) := by
  obtain ⟨prepared, hp, trace, nextEq, recordEq⟩ := success
  have sizes := trace_sizes size trace
  rw [indexedInputs_data, ModernClassifierSeededSequence.prepare_sizes] at sizes
  have shape := ModernClassifierShuffle.prepare_sizes hp
  have length := congrArg List.length sizes
  simp only [List.length_map] at length
  have nextAug := congrArg Generators.augmentation nextEq
  have nextShuffle := congrArg Generators.shuffle nextEq
  have nextShake := congrArg Generators.shake nextEq
  dsimp only [nextGenerators] at nextAug nextShuffle nextShake
  rw [ModernClassifierShuffle.prepare_nextSeed hp] at nextShuffle
  rw [shape.1] at nextShake
  have positions := (ModernClassifierShuffle.prepare_positions hp).map Fin.val
  have testEq := congrArg PassRecord.test recordEq
  dsimp only [measuredRecord] at testEq
  refine ⟨congrArg PassRecord.pass recordEq, congrArg PassRecord.firstUpdate recordEq,
    congrArg PassRecord.before recordEq, congrArg PassRecord.after recordEq,
    testEq, congrArg PassRecord.trajectory recordEq,
    length.trans shape.1, ?_, nextAug, nextShuffle, nextShake, ?_⟩
  · rw [sizes]
    exact shape.2
  · rw [congrArg PassRecord.positions recordEq]
    exact positions

theorem PassSuccess.lossMeaning
    {step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State))}
    (size : ∀ current input world nextWorld record next,
      step current input world = .ok (.ok (record, next)) nextWorld → record.size = input.2.size)
    {protocol : Protocol} {train test : Dataset} {nonempty : 0 < test.size} {unique : UniqueIds test}
    {pass : Nat} {current next : Carried cfg State} {world nextWorld : Void IO.RealWorld}
    {record : PassRecord test.size}
    (success : PassSuccess step protocol train test nonempty unique pass current world
      record next nextWorld)
    {decoded : List AdamW.MatchedLoss.BatchLoss} {mean : Rat}
    (measured : record.trajectory = .ok (decoded, mean)) :
    LossMeaning record.records decoded mean ∧ AdamW.MatchedLoss.totalExamples decoded = train.size := by
  have facts := success.quantities size
  have loss : trajectoryLoss record.records = .ok (decoded, mean) :=
    facts.2.2.2.2.2.1.symm.trans measured
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning loss
  exact ⟨meaning, meaning.denominator.trans facts.2.2.2.2.2.2.2.1⟩

end Consequences

/-- Every member of the returned ordered curve expands to one actual complete
pass in the single chronology obtained from the whole Adam caller. -/
theorem adam_curve (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamFamily Binary32)) test.size)
    (returned : adam cfg setting lam protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld)
    (record : PassRecord test.size) (member : record ∈ result.completed) :
    ∃ pass before after start finish,
      PassSuccess (adamStep cfg lam (protocol.updates train.size) setting.learningRate)
        protocol train test nonempty unique pass before start record after finish ∧
      record.test = testAt protocol test nonempty unique after.2.augmentation after.1 ∧
      record.trajectory = trajectoryLoss record.records ∧
      (record.records.map StepRecord.size).sum = train.size := by
  obtain ⟨_, _, trace⟩ := adam_return cfg setting lam protocol train test nonempty unique
    generators world finalWorld result returned
  obtain ⟨pass, before, after, start, finish, hp⟩ := trace.member record member
  have success := runPass_success (adamStep cfg lam (protocol.updates train.size) setting.learningRate)
    protocol train test nonempty unique pass before start finish record after hp
  have facts := success.quantities
    (scheduledStep_size (adamOptimize cfg lam) (adamAction cfg lam)
      ModernClassifierContinuation.adamSetRate (protocol.updates train.size) setting.learningRate)
  exact ⟨pass, before, after, start, finish, success, facts.2.2.2.2.1,
    facts.2.2.2.2.2.1, facts.2.2.2.2.2.2.2.1⟩

theorem adamW_curve (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld)
    (record : PassRecord test.size) (member : record ∈ result.completed) :
    ∃ pass before after start finish,
      PassSuccess (adamWStep cfg (protocol.updates train.size) setting.learningRate)
        protocol train test nonempty unique pass before start record after finish ∧
      record.test = testAt protocol test nonempty unique after.2.augmentation after.1 ∧
      record.trajectory = trajectoryLoss record.records ∧
      (record.records.map StepRecord.size).sum = train.size := by
  obtain ⟨_, _, trace⟩ := adamW_return cfg setting protocol train test nonempty unique
    generators world finalWorld result returned
  obtain ⟨pass, before, after, start, finish, hp⟩ := trace.member record member
  have success := runPass_success (adamWStep cfg (protocol.updates train.size) setting.learningRate)
    protocol train test nonempty unique pass before start finish record after hp
  have facts := success.quantities
    (scheduledStep_size (adamWOptimize cfg) (adamWAction cfg)
      ModernClassifierContinuation.adamWSetRate (protocol.updates train.size) setting.learningRate)
  exact ⟨pass, before, after, start, finish, success, facts.2.2.2.2.1,
    facts.2.2.2.2.2.1, facts.2.2.2.2.2.2.2.1⟩

section FailureConsequences

variable {cfg : ModernShakeClassifier.ClassifierConfig}
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

/-- A stop includes the actual preprocessing state and, if preparation
succeeded, the exact successful batch prefix and failing indexed call. -/
def PassStopped
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train : Dataset) (pass : Nat) (current : Carried cfg State)
    (world : Void IO.RealWorld) (failure : PassFailure) (nextWorld : Void IO.RealWorld) : Prop :=
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  match failure with
  | .preparation augmentationAfter original =>
      augmentationAfter = augmented.2 ∧
      ModernClassifierShuffle.prepare augmented.1 protocol.trainName
        protocol.trainBatchSize current.2.shuffle = .error original ∧ nextWorld = world
  | .steps augmentationAfter shuffleAfter positions original =>
      ∃ prepared : ModernClassifierShuffle.PreparedPass augmented.1,
        ModernClassifierShuffle.prepare augmented.1 protocol.trainName
          protocol.trainBatchSize current.2.shuffle = .ok prepared ∧
        augmentationAfter = augmented.2 ∧ shuffleAfter = prepared.nextLoader.seed ∧
        positions = originalPositions prepared ∧
        ∃ done failing remaining records reached middle,
          indexedInputs (pass * protocol.batches train.size)
              (ModernClassifierSeededSequence.prepare current.2.shake prepared.data) =
            done ++ failing :: remaining ∧
          original.index = done.length ∧
          SequenceTrace step current.1 done world records reached middle ∧
          step reached failing middle = .ok (.error original.failure) nextWorld

private theorem runPass_failure
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) (world nextWorld : Void IO.RealWorld)
    (failure : PassFailure)
    (returned : runPass step protocol train test nonempty unique pass current world =
      .ok (.error failure) nextWorld) :
    PassStopped step protocol train pass current world failure nextWorld := by
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  cases hp : ModernClassifierShuffle.prepare augmented.1 protocol.trainName
      protocol.trainBatchSize current.2.shuffle with
  | error original =>
      dsimp only [augmented] at hp
      simp only [runPass, hp] at returned
      change (EST.Out.ok (Except.error (PassFailure.preparation augmented.2 original)) world :
        EST.Out IO.Error IO.RealWorld
          (Except PassFailure (PassRecord test.size × Carried cfg State))) =
        EST.Out.ok (Except.error failure) nextWorld at returned
      injection returned with hvalue hworld
      have same := Except.error.inj hvalue
      subst failure
      subst nextWorld
      exact ⟨rfl, hp, rfl⟩
  | ok prepared =>
      let inputs := indexedInputs (pass * protocol.batches train.size)
        (ModernClassifierSeededSequence.prepare current.2.shake prepared.data)
      dsimp only [augmented] at hp
      simp only [runPass, hp] at returned
      change (runFrom step 0 current.1 inputs >>= _) world = _ at returned
      cases hr : runFrom step 0 current.1 inputs world with
      | error error token => rw [io_bind_error hr] at returned; cases returned
      | ok result token =>
          rw [io_bind_ok hr] at returned
          cases result with
          | ok trained => cases returned
          | error original =>
              change (EST.Out.ok (Except.error (PassFailure.steps augmented.2 prepared.nextLoader.seed
                (originalPositions prepared) original)) token :
                  EST.Out IO.Error IO.RealWorld
                    (Except PassFailure (PassRecord test.size × Carried cfg State))) =
                EST.Out.ok (Except.error failure) nextWorld at returned
              injection returned with hvalue hworld
              have same := Except.error.inj hvalue
              subst failure
              subst nextWorld
              refine ⟨prepared, hp, rfl, rfl, rfl, ?_⟩
              simpa only [Nat.zero_add] using
                (runFrom_failure_iff step 0 current.1 inputs world token
                  original.index original.failure).1 hr

end FailureConsequences

theorem RunTrace.stopped {Carried : Type} {testSize : Nat}
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld)
    (stop : Stop) (stopped : result.stopped = some stop) :
    ∃ entryWorld, step stop.pass result.lastComplete entryWorld =
      .ok (.error stop.failure) finalWorld := by
  induction trace with
  | nil => cases stopped
  | stop returned =>
      have same := Option.some.inj stopped
      cases same
      exact ⟨_, returned⟩
  | cons returned rest ih => exact ih stopped

theorem RunTrace.length_le {Carried : Type} {testSize : Nat}
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld) :
    result.completed.length ≤ remaining := by
  induction trace with
  | nil => exact Nat.le_refl 0
  | stop => exact Nat.zero_le _
  | cons returned rest ih => exact Nat.succ_le_succ ih

theorem RunTrace.complete_length {Carried : Type} {testSize : Nat}
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld)
    (complete : result.stopped = none) : result.completed.length = remaining := by
  induction trace with
  | nil => rfl
  | stop => cases complete
  | cons returned rest ih => exact congrArg Nat.succ (ih complete)

theorem adam_stop (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamFamily Binary32)) test.size)
    (returned : adam cfg setting lam protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) (stop : Stop) (stopped : result.stopped = some stop) :
    ∃ entryWorld, PassStopped (adamStep cfg lam (protocol.updates train.size) setting.learningRate)
      protocol train stop.pass result.lastComplete entryWorld stop.failure finalWorld := by
  obtain ⟨_, _, trace⟩ := adam_return cfg setting lam protocol train test nonempty unique
    generators world finalWorld result returned
  obtain ⟨entryWorld, failed⟩ := trace.stopped stop stopped
  exact ⟨entryWorld, runPass_failure _ protocol train test nonempty unique stop.pass
    result.lastComplete entryWorld finalWorld stop.failure failed⟩

theorem adamW_stop (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) (stop : Stop) (stopped : result.stopped = some stop) :
    ∃ entryWorld, PassStopped (adamWStep cfg (protocol.updates train.size) setting.learningRate)
      protocol train stop.pass result.lastComplete entryWorld stop.failure finalWorld := by
  obtain ⟨_, _, trace⟩ := adamW_return cfg setting protocol train test nonempty unique
    generators world finalWorld result returned
  obtain ⟨entryWorld, failed⟩ := trace.stopped stop stopped
  exact ⟨entryWorld, runPass_failure _ protocol train test nonempty unique stop.pass
    result.lastComplete entryWorld finalWorld stop.failure failed⟩

section OptimizerHistory

theorem adamStep_shared (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamFamily Binary32))
    (returned : adamStep cfg lam total base current input world = .ok (.ok (record, next)) nextWorld)
    (setting : AdamSetting Binary32) (count : Nat)
    (shared : AdamShared setting count
      (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
      current.optimizerStates) :
    ∃ sample : Scalar.Sample total input.1 base,
      Scalar.sample total input.1 base = .ok sample ∧
      AdamShared { setting with learningRate := sample.rate } (count + 1)
        (ModernShakeClassifier.classifierRequiresGrad next.size next.positive cfg) next.optimizerStates := by
  obtain ⟨sample, sampled, actual⟩ := (adamStep_success cfg lam total base current input
    world nextWorld record next).1 returned
  have sequence := runFrom_of_trace
    (batchStep (adamOptimize cfg lam) (adamAction cfg lam))
    (SequenceTrace.cons actual (SequenceTrace.nil next nextWorld)) 0
  have fields := setAdamRate_shared sample.rate setting count
    (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
    current.optimizerStates shared
  have result := adamSequence_shared cfg lam
    (ModernClassifierContinuation.adamSetRate sample.rate current) [input.2]
    world nextWorld [record] next sequence { setting with learningRate := sample.rate } count fields
  exact ⟨sample, sampled, result⟩

theorem adamWStep_shared (cfg : ModernShakeClassifier.ClassifierConfig)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamWFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamWFamily Binary32))
    (returned : adamWStep cfg total base current input world = .ok (.ok (record, next)) nextWorld)
    (setting : AdamWSetting Binary32) (count : Nat)
    (shared : AdamWShared setting count
      (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
      current.optimizerStates) :
    ∃ sample : Scalar.Sample total input.1 base,
      Scalar.sample total input.1 base = .ok sample ∧
      AdamWShared { setting with learningRate := sample.rate } (count + 1)
        (ModernShakeClassifier.classifierRequiresGrad next.size next.positive cfg) next.optimizerStates := by
  obtain ⟨sample, sampled, actual⟩ := (adamWStep_success cfg total base current input
    world nextWorld record next).1 returned
  have sequence := runFrom_of_trace
    (batchStep (adamWOptimize cfg) (adamWAction cfg))
    (SequenceTrace.cons actual (SequenceTrace.nil next nextWorld)) 0
  have fields := setAdamWRate_shared sample.rate setting count
    (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
    current.optimizerStates shared
  have result := adamWSequence_shared cfg
    (ModernClassifierContinuation.adamWSetRate sample.rate current) [input.2]
    world nextWorld [record] next sequence { setting with learningRate := sample.rate } count fields
  exact ⟨sample, sampled, result⟩

end OptimizerHistory

theorem Scalar.nonnegative_finite (value : Binary32) (checked : Scalar.nonnegative value = true) :
    FloatLib.Floats.ExecFloat.Binary.isFinite value = true := by
  cases h : FloatLib.Floats.ExecFloat.Binary.isFinite value with
  | false =>
      have none := (ModernBinaryTop1.toRat?_eq_none_iff value).2 h
      simp [Scalar.nonnegative, none] at checked
  | true => rfl

theorem Scalar.unitInterval_finite (value : Binary32) (checked : Scalar.unitInterval value = true) :
    FloatLib.Floats.ExecFloat.Binary.isFinite value = true := by
  cases h : FloatLib.Floats.ExecFloat.Binary.isFinite value with
  | false =>
      have none := (ModernBinaryTop1.toRat?_eq_none_iff value).2 h
      simp [Scalar.unitInterval, none] at checked
  | true => rfl

private theorem scheduledStep_failure {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (setRate : Binary32 → TrainingState cfg State → TrainingState cfg State)
    (total : Nat) (base : Binary32) (current : TrainingState cfg State)
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld) (failure : StepFailure)
    (returned : scheduledStep optimize action setRate total base current input world =
      .ok (.error failure) nextWorld) :
    match failure with
    | .schedule original => Scalar.sample total input.1 base = .error original ∧ nextWorld = world
    | .batch original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep optimize action (setRate sample.rate current) input.2 world =
          .ok (.error original) nextWorld
    | .io original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep optimize action (setRate sample.rate current) input.2 world =
          .error original nextWorld := by
  cases hs : Scalar.sample total input.1 base with
  | error original =>
      simp only [scheduledStep, hs] at returned
      change (EST.Out.ok (Except.error (StepFailure.schedule original)) world :
        EST.Out IO.Error IO.RealWorld
          (Except StepFailure (StepRecord × TrainingState cfg State))) =
        EST.Out.ok (Except.error failure) nextWorld at returned
      injection returned with hvalue hworld
      have same : StepFailure.schedule original = failure := Except.error.inj hvalue
      subst failure
      exact ⟨by simp only [hs], hworld.symm⟩
  | ok sample =>
      simp only [scheduledStep, hs] at returned
      cases ha : batchStep optimize action (setRate sample.rate current) input.2 world with
      | error original token =>
          simp only [captureBatch, ha] at returned
          injection returned with hvalue hworld
          have same : StepFailure.io original = failure := Except.error.inj hvalue
          subst failure
          subst nextWorld
          exact ⟨sample, by simp only [hs], ha⟩
      | ok outcome token =>
          cases outcome with
          | error original =>
              simp only [captureBatch, ha] at returned
              injection returned with hvalue hworld
              have same : StepFailure.batch original = failure := Except.error.inj hvalue
              subst failure
              subst nextWorld
              exact ⟨sample, by simp only [hs], ha⟩
          | ok value =>
              simp only [captureBatch, ha] at returned
              cases returned

theorem adamStep_failure (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld) (failure : StepFailure)
    (returned : adamStep cfg lam total base current input world = .ok (.error failure) nextWorld) :
    match failure with
    | .schedule original => Scalar.sample total input.1 base = .error original ∧ nextWorld = world
    | .batch original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamOptimize cfg lam) (adamAction cfg lam)
          (ModernClassifierContinuation.adamSetRate sample.rate current) input.2 world =
            .ok (.error original) nextWorld
    | .io original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamOptimize cfg lam) (adamAction cfg lam)
          (ModernClassifierContinuation.adamSetRate sample.rate current) input.2 world =
            .error original nextWorld := by
  cases failure <;> exact scheduledStep_failure _ _ _ _ _ _ _ _ _ _ returned

theorem adamWStep_failure (cfg : ModernShakeClassifier.ClassifierConfig)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamWFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld) (failure : StepFailure)
    (returned : adamWStep cfg total base current input world = .ok (.error failure) nextWorld) :
    match failure with
    | .schedule original => Scalar.sample total input.1 base = .error original ∧ nextWorld = world
    | .batch original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamWOptimize cfg) (adamWAction cfg)
          (ModernClassifierContinuation.adamWSetRate sample.rate current) input.2 world =
            .ok (.error original) nextWorld
    | .io original => ∃ sample : Scalar.Sample total input.1 base,
        Scalar.sample total input.1 base = .ok sample ∧
        batchStep (adamWOptimize cfg) (adamWAction cfg)
          (ModernClassifierContinuation.adamWSetRate sample.rate current) input.2 world =
            .error original nextWorld := by
  cases failure <;> exact scheduledStep_failure _ _ _ _ _ _ _ _ _ _ returned

private theorem scheduledStep_ne_error {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize SeedCounter cfg State) (action : BatchAction optimize)
    (setRate : Binary32 → TrainingState cfg State → TrainingState cfg State)
    (total : Nat) (base : Binary32) (current : TrainingState cfg State)
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld) (error : IO.Error) :
    scheduledStep optimize action setRate total base current input world ≠ .error error nextWorld := by
  cases hs : Scalar.sample total input.1 base with
  | error original =>
      intro thrown
      simp only [scheduledStep, hs] at thrown
      change (EST.Out.ok (Except.error (StepFailure.schedule original)) world :
        EST.Out IO.Error IO.RealWorld
          (Except StepFailure (StepRecord × TrainingState cfg State))) =
        EST.Out.error error nextWorld at thrown
      cases thrown
  | ok sample =>
      cases ha : batchStep optimize action (setRate sample.rate current) input.2 world with
      | error original token => simp [scheduledStep, hs, captureBatch, ha]
      | ok outcome token => cases outcome <;> simp [scheduledStep, hs, captureBatch, ha]

theorem RunTrace.indices {Carried : Type} {testSize : Nat}
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    (named : ∀ index current world record next nextWorld,
      step index current world = .ok (.ok (record, next)) nextWorld → record.pass = index)
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld) :
    result.completed.map PassRecord.pass = List.range' index result.completed.length := by
  induction trace with
  | nil => rfl
  | stop => rfl
  | @cons index remaining current next world middle final record tail returned rest ih =>
      simpa only [RunResult.prepend, List.map_cons, List.length_cons, List.range'_succ,
        named _ _ _ _ _ _ returned] using congrArg (index :: ·) ih

theorem RunTrace.stop_index {Carried : Type} {testSize : Nat}
    {step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried))}
    {index remaining : Nat} {current : Carried} {world finalWorld : Void IO.RealWorld}
    {result : RunResult Carried testSize}
    (trace : RunTrace step index remaining current world result finalWorld)
    (stop : Stop) (stopped : result.stopped = some stop) :
    stop.pass = index + result.completed.length := by
  induction trace with
  | nil => cases stopped
  | stop returned =>
      have same := Option.some.inj stopped
      cases same
      exact (Nat.add_zero _).symm
  | cons returned rest ih =>
      have previous := ih stopped
      change stop.pass = _ + (_ + 1)
      omega

private theorem runPass_named {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) (world : Void IO.RealWorld)
    (record : PassRecord test.size) (next : Carried cfg State) (nextWorld : Void IO.RealWorld)
    (returned : runPass step protocol train test nonempty unique pass current world =
      .ok (.ok (record, next)) nextWorld) : record.pass = pass := by
  obtain ⟨_, _, _, _, same⟩ :=
    runPass_success step protocol train test nonempty unique pass current world nextWorld record next returned
  exact congrArg PassRecord.pass same

theorem adam_order (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamFamily Binary32)) test.size)
    (returned : adam cfg setting lam protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) :
    result.completed.map PassRecord.pass = List.range' 0 result.completed.length ∧
      result.completed.length ≤ protocol.passes := by
  obtain ⟨_, _, trace⟩ := adam_return cfg setting lam protocol train test nonempty unique
    generators world finalWorld result returned
  exact ⟨trace.indices (runPass_named _ protocol train test nonempty unique), trace.length_le⟩

theorem adamW_order (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : RunResult (Carried cfg (AdamWFamily Binary32)) test.size)
    (returned : adamW cfg setting protocol train test nonempty unique generators world =
      .ok (.ok result) finalWorld) :
    result.completed.map PassRecord.pass = List.range' 0 result.completed.length ∧
      result.completed.length ≤ protocol.passes := by
  obtain ⟨_, _, trace⟩ := adamW_return cfg setting protocol train test nonempty unique
    generators world finalWorld result returned
  exact ⟨trace.indices (runPass_named _ protocol train test nonempty unique), trace.length_le⟩

theorem adamStep_size (cfg : ModernShakeClassifier.ClassifierConfig) (lam : Binary32)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamFamily Binary32))
    (returned : adamStep cfg lam total base current input world = .ok (.ok (record, next)) nextWorld) :
    record.size = input.2.size := scheduledStep_size _ _ _ _ _ _ _ _ _ _ _ returned

theorem adamWStep_size (cfg : ModernShakeClassifier.ClassifierConfig)
    (total : Nat) (base : Binary32) (current : TrainingState cfg (AdamWFamily Binary32))
    (input : IndexedBatch) (world nextWorld : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg (AdamWFamily Binary32))
    (returned : adamWStep cfg total base current input world = .ok (.ok (record, next)) nextWorld) :
    record.size = input.2.size := scheduledStep_size _ _ _ _ _ _ _ _ _ _ _ returned

theorem adamPass_success (cfg : ModernShakeClassifier.ClassifierConfig) (lam base : Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg (AdamFamily Binary32))
    (world nextWorld : Void IO.RealWorld) (record : PassRecord test.size)
    (next : Carried cfg (AdamFamily Binary32))
    (returned : adamPass cfg lam base protocol train test nonempty unique pass current world =
      .ok (.ok (record, next)) nextWorld) :
    PassSuccess (adamStep cfg lam (protocol.updates train.size) base)
      protocol train test nonempty unique pass current world record next nextWorld :=
  runPass_success _ _ _ _ _ _ _ _ _ _ _ _ returned

theorem adamWPass_success (cfg : ModernShakeClassifier.ClassifierConfig) (base : Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg (AdamWFamily Binary32))
    (world nextWorld : Void IO.RealWorld) (record : PassRecord test.size)
    (next : Carried cfg (AdamWFamily Binary32))
    (returned : adamWPass cfg base protocol train test nonempty unique pass current world =
      .ok (.ok (record, next)) nextWorld) :
    PassSuccess (adamWStep cfg (protocol.updates train.size) base)
      protocol train test nonempty unique pass current world record next nextWorld :=
  runPass_success _ _ _ _ _ _ _ _ _ _ _ _ returned

theorem indexedInputs_indices (offset : Nat) (inputs : List (BatchInput SeedCounter)) :
    (indexedInputs offset inputs).map Prod.fst = List.range' offset inputs.length := by
  induction inputs generalizing offset with
  | nil => rfl
  | cons input rest ih =>
      simpa [indexedInputs, List.range'_succ] using congrArg (offset :: ·) (ih (offset + 1))

theorem measuredRecord_retains {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (protocol : Protocol) (test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass offset : Nat) (positions : List Nat) (before after : Generators)
    (records : List StepRecord) (checkpoint : TrainingState cfg State) :
    let record := measuredRecord protocol test nonempty unique pass offset positions before after records checkpoint
    record.records = records ∧ record.after = after ∧
      record.test = testAt protocol test nonempty unique after.augmentation checkpoint ∧
      record.trajectory = trajectoryLoss records ∧
      (ModernClassifierPreprocessing.validationDataset test after.augmentation).2 = after.augmentation := by
  dsimp only [measuredRecord]
  exact ⟨rfl, rfl, rfl, rfl,
    ModernClassifierPreprocessing.validationDataset_state test after.augmentation⟩

theorem PassSuccess.records_sizes {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State))}
    (size : ∀ current input world nextWorld record next,
      step current input world = .ok (.ok (record, next)) nextWorld → record.size = input.2.size)
    {protocol : Protocol} {train test : Dataset} {nonempty : 0 < test.size} {unique : UniqueIds test}
    {pass : Nat} {current next : Carried cfg State} {world nextWorld : Void IO.RealWorld}
    {record : PassRecord test.size}
    (success : PassSuccess step protocol train test nonempty unique pass current world
      record next nextWorld) :
    ∃ prepared : ModernClassifierShuffle.PreparedPass
        (ModernClassifierPreprocessing.trainingDataset train current.2.augmentation).1,
      ModernClassifierShuffle.prepare
        (ModernClassifierPreprocessing.trainingDataset train current.2.augmentation).1
        protocol.trainName protocol.trainBatchSize current.2.shuffle = .ok prepared ∧
      record.records.map StepRecord.size = prepared.data.map DataBatch.size := by
  obtain ⟨prepared, hp, trace, _, _⟩ := success
  have sizes := trace_sizes size trace
  rw [indexedInputs_data, ModernClassifierSeededSequence.prepare_sizes] at sizes
  exact ⟨prepared, hp, sizes⟩

private theorem runPass_ne_error {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (step : TrainingState cfg State → IndexedBatch →
      IO (Except StepFailure (StepRecord × TrainingState cfg State)))
    (never : ∀ current input world nextWorld error,
      step current input world ≠ EST.Out.error error nextWorld)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (pass : Nat) (current : Carried cfg State) (world nextWorld : Void IO.RealWorld) (error : IO.Error) :
    runPass step protocol train test nonempty unique pass current world ≠ .error error nextWorld := by
  intro thrown
  let augmented := ModernClassifierPreprocessing.trainingDataset train current.2.augmentation
  cases hp : ModernClassifierShuffle.prepare augmented.1 protocol.trainName
      protocol.trainBatchSize current.2.shuffle with
  | error failure =>
      dsimp only [augmented] at hp
      simp only [runPass, hp] at thrown
      cases thrown
  | ok prepared =>
      let inputs := indexedInputs (pass * protocol.batches train.size)
        (ModernClassifierSeededSequence.prepare current.2.shake prepared.data)
      dsimp only [augmented] at hp
      simp only [runPass, hp] at thrown
      change (runFrom step 0 current.1 inputs >>= _) world = _ at thrown
      cases hr : runFrom step 0 current.1 inputs world with
      | error original token =>
          obtain ⟨done, failing, remaining, records, reached, middle, _, _, failed⟩ :=
            (runFrom_throw_iff step 0 current.1 inputs world token original).1 hr
          exact never reached failing middle token original failed
      | ok result token =>
          rw [io_bind_ok hr] at thrown
          cases result <;> cases thrown

private theorem passes_ne_error {Carried : Type} {testSize : Nat}
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried)))
    (never : ∀ index current world nextWorld error,
      step index current world ≠ EST.Out.error error nextWorld)
    (remaining : Nat) : ∀ index current world nextWorld error,
      passes step index remaining current world ≠ EST.Out.error error nextWorld := by
  induction remaining with
  | zero => intro index current world nextWorld error impossible; cases impossible
  | succ remaining ih =>
      intro index current world nextWorld error impossible
      cases hs : step index current world with
      | error original token => exact never index current world token original hs
      | ok result token =>
          cases result with
          | error failure => simp only [passes, hs] at impossible; cases impossible
          | ok produced =>
              rcases produced with ⟨record, next⟩
              cases ht : passes step (index + 1) remaining next token with
              | error original final => exact ih (index + 1) next token final original ht
              | ok tail final => simp only [passes, hs, ht] at impossible; cases impossible

private theorem startRun_ne_error {Carried : Type} {testSize : Nat}
    (protocol : Protocol) (trainSize : Nat) (base : Binary32)
    (initial : (0 < protocol.trainBatchSize) → Carried)
    (step : Nat → Carried → IO (Except PassFailure (PassRecord testSize × Carried)))
    (never : ∀ index current world nextWorld error,
      step index current world ≠ EST.Out.error error nextWorld)
    (world nextWorld : Void IO.RealWorld) (error : IO.Error) :
    startRun protocol trainSize base initial step world ≠ .error error nextWorld := by
  intro thrown
  by_cases valid : protocol.Valid trainSize
  · by_cases baseOK : Scalar.nonnegative base = true
    · simp only [startRun, dif_pos valid, if_pos baseOK] at thrown
      cases hr : passes step 0 protocol.passes (initial valid.2.2.1) world with
      | error original token =>
          exact passes_ne_error step never protocol.passes 0 (initial valid.2.2.1) world token original hr
      | ok result token => rw [io_bind_ok hr] at thrown; cases thrown
    · simp only [startRun, dif_pos valid, if_neg baseOK] at thrown; cases thrown
  · simp only [startRun, dif_neg valid] at thrown; cases thrown

/-- All batch IO exceptions become indexed retained failures; none can bypass
the completed-pass prefix through the outer IO error channel. -/
theorem adam_no_uncaught (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (train test : Dataset)
    (nonempty : 0 < test.size) (unique : UniqueIds test) (generators : Generators)
    (world nextWorld : Void IO.RealWorld) (error : IO.Error) :
    adam cfg setting lam protocol train test nonempty unique generators world ≠ .error error nextWorld :=
  startRun_ne_error _ _ _ _ _
    (runPass_ne_error _ (scheduledStep_ne_error (adamOptimize cfg lam) (adamAction cfg lam)
      ModernClassifierContinuation.adamSetRate (protocol.updates train.size) setting.learningRate)
      protocol train test nonempty unique) world nextWorld error

theorem adamW_no_uncaught (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (train test : Dataset) (nonempty : 0 < test.size)
    (unique : UniqueIds test) (generators : Generators) (world nextWorld : Void IO.RealWorld)
    (error : IO.Error) :
    adamW cfg setting protocol train test nonempty unique generators world ≠ .error error nextWorld :=
  startRun_ne_error _ _ _ _ _
    (runPass_ne_error _ (scheduledStep_ne_error (adamWOptimize cfg) (adamWAction cfg)
      ModernClassifierContinuation.adamWSetRate (protocol.updates train.size) setting.learningRate)
      protocol train test nonempty unique) world nextWorld error

end ModernClassifierScheduledExperiment
