import ModernClassifierCifarInput
import ModernClassifierScheduledExperiment

/-!
The supplied six binary contents are decoded before the scheduled Adam/AdamW
application is called. Successful decoding determines the exact training and
test datasets, including their raw byte-valued pixels. The existing caller
performs fresh preprocessing and retains its own continued state and failures.
No filesystem operation, realized execution, historical association, native
agreement, measurement tolerance or empirical advantage is asserted.
-/

namespace ModernClassifierCifarExperiment

open ModernClassifierCifarInput
open ModernClassifierLabelledData (Dataset UniqueIds stream evaluationSet)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierScheduledExperiment
open ModernClassifierTrainingSequence (StepRecord)
open ModernClassifierTrainedMeasurement (adamStart adamWStart)
open ModernClassifierTrajectoryLoss (trajectoryLoss)

/-- Input failure and caller configuration failure retain their original payloads. -/
inductive Failure where
  | input (original : FileFailure)
  | configuration (original : ConfigurationFailure)

/-- Only the dependent dimension is packaged around the unchanged caller result. -/
structure Result (Carried : Type) where
  testSize : Nat
  run : RunResult Carried testSize

theorem test_nonempty {raw : RawInput} {data : Dataset × Dataset}
    (decoded : decodeSix raw = .ok data) : 0 < data.2.size := by
  have sized := (decodeSix_sizes decoded).2
  omega

private def decodeAndRun {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size))) :
    IO (Except Failure (Result Carried)) := fun world =>
  match decoded : decodeSix raw with
  | .error original => .ok (.error (.input original)) world
  | .ok data =>
      match call data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2 world with
      | .error original nextWorld => .error original nextWorld
      | .ok (.error original) nextWorld => .ok (.error (.configuration original)) nextWorld
      | .ok (.ok result) nextWorld => .ok (.ok ⟨data.2.size, result⟩) nextWorld

/-- Decode the actual supplied bytes, then call precisely the existing scheduled Adam. -/
def adam (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (raw : RawInput) (generators : Generators) :
    IO (Except Failure (Result (Carried cfg (AdamFamily Binary32)))) :=
  decodeAndRun raw fun train test nonempty unique =>
    ModernClassifierScheduledExperiment.adam cfg setting lam protocol train test
      nonempty unique generators

/-- Decode the same designated format, then call precisely the existing scheduled AdamW. -/
def adamW (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (protocol : Protocol) (raw : RawInput) (generators : Generators) :
    IO (Except Failure (Result (Carried cfg (AdamWFamily Binary32)))) :=
  decodeAndRun raw fun train test nonempty unique =>
    ModernClassifierScheduledExperiment.adamW cfg setting protocol train test
      nonempty unique generators

private theorem decodeAndRun_success {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    (world finalWorld : Void IO.RealWorld) (result : Result Carried)
    (returned : decodeAndRun raw call world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult Carried data.2.size),
      call data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2 world =
        .ok (.ok actual) finalWorld ∧ result = ⟨data.2.size, actual⟩ := by
  unfold decodeAndRun at returned
  split at returned
  · cases returned
  · rename_i data decoded
    refine ⟨data, decoded, ?_⟩
    split at returned
    · cases returned
    · cases returned
    · rename_i actual nextWorld called
      injection returned with same token
      have equal := Except.ok.inj same
      subst result
      subst finalWorld
      exact ⟨actual, called, rfl⟩

private theorem decodeAndRun_of_return {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld) (actual : RunResult Carried data.2.size)
    (called : call data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2 world =
      .ok (.ok actual) finalWorld) :
    decodeAndRun raw call world = .ok (.ok ⟨data.2.size, actual⟩) finalWorld := by
  unfold decodeAndRun
  split
  · rename_i original failed
    rw [decoded] at failed
    cases failed
  · rename_i found found_eq
    have same : found = data := Except.ok.inj (found_eq.symm.trans decoded)
    subst found
    rw [called]

private theorem decodeAndRun_input_iff {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    (world finalWorld : Void IO.RealWorld) (failure : FileFailure) :
    decodeAndRun raw call world = .ok (.error (.input failure)) finalWorld ↔
      decodeSix raw = .error failure ∧ finalWorld = world := by
  unfold decodeAndRun
  split
  · rename_i original decoded
    simp [decoded, eq_comm]
  · rename_i data decoded
    split <;> simp [decoded]

private theorem decodeAndRun_configuration {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (returned : decodeAndRun raw call world = .ok (.error (.configuration failure)) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data),
      call data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2 world =
        .ok (.error failure) finalWorld := by
  unfold decodeAndRun at returned
  split at returned
  · cases returned
  · rename_i data decoded
    refine ⟨data, decoded, ?_⟩
    split at returned
    · cases returned
    · rename_i original nextWorld called
      injection returned with same token
      have equal := Failure.configuration.inj (Except.error.inj same)
      subst failure
      subst finalWorld
      exact called
    · cases returned

private theorem decodeAndRun_of_configuration {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (called : call data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2 world =
      .ok (.error failure) finalWorld) :
    decodeAndRun raw call world = .ok (.error (.configuration failure)) finalWorld := by
  unfold decodeAndRun
  split
  · rename_i original failed
    rw [decoded] at failed
    cases failed
  · rename_i found found_eq
    have same : found = data := Except.ok.inj (found_eq.symm.trans decoded)
    subst found
    rw [called]

private theorem decodeAndRun_no_uncaught {Carried : Type} (raw : RawInput)
    (call : (train test : Dataset) → (0 < test.size) → UniqueIds test →
      IO (Except ConfigurationFailure (RunResult Carried test.size)))
    (never : ∀ train test nonempty unique world finalWorld error,
      call train test nonempty unique world ≠ EST.Out.error error finalWorld)
    (world finalWorld : Void IO.RealWorld) (error : IO.Error) :
    decodeAndRun raw call world ≠ .error error finalWorld := by
  intro thrown
  unfold decodeAndRun at thrown
  split at thrown
  · cases thrown
  · rename_i data decoded
    split at thrown
    · rename_i original nextWorld called
      exact never _ _ _ _ _ _ _ called
    · cases thrown
    · cases thrown

/-- The original file/record associations and raw byte scale, derived from decoding.
These are proof fields, not another representation of the input or run state. -/
structure DecodedContents (raw : RawInput) (data : Dataset × Dataset) : Prop where
  trainingSize : data.1.size = 50000
  testSize : data.2.size = 10000
  valid : InputValid raw
  trainingUnique : UniqueIds data.1
  testUnique : UniqueIds data.2
  training : ∀ file : Fin 5,
    ∃ length : (raw.training file).size = recordBytes * recordsPerFile,
      ∀ record : Fin recordsPerFile,
        let entry := data.1.entry (Fin.cast trainingSize.symm (trainingPosition file record))
        entry.exampleId = Nat.repr (recordsPerFile * file.val + record.val) ∧
        entry.label.val = (labelByte (raw.training file) length record).toNat ∧
        ∀ (channel : Fin 3) (row column : Fin 32),
          imageCoordinate entry.image channel row column =
            pixelScalar (pixelByte (raw.training file) length record channel row column) ∧
          FloatLib.Floats.ExecFloat.Binary.toRat?
            (imageCoordinate entry.image channel row column) =
              some ((pixelByte (raw.training file) length record channel row column).toNat : Rat)
  test : ∃ length : raw.test.size = recordBytes * recordsPerFile,
    ∀ record : Fin recordsPerFile,
      let entry := data.2.entry (Fin.cast testSize.symm record)
      entry.exampleId = Nat.repr (50000 + record.val) ∧
      entry.label.val = (labelByte raw.test length record).toNat ∧
      ∀ (channel : Fin 3) (row column : Fin 32),
        imageCoordinate entry.image channel row column =
          pixelScalar (pixelByte raw.test length record channel row column) ∧
        FloatLib.Floats.ExecFloat.Binary.toRat?
          (imageCoordinate entry.image channel row column) =
            some ((pixelByte raw.test length record channel row column).toNat : Rat)
  trainingIdentities : ∀ position : Fin data.1.size,
    (data.1.entry position).exampleId = Nat.repr position.val
  testIdentities : ∀ position : Fin data.2.size,
    (data.2.entry position).exampleId = Nat.repr (50000 + position.val)

theorem decoded_contents {raw : RawInput} {data : Dataset × Dataset}
    (decoded : decodeSix raw = .ok data) : DecodedContents raw data := by
  refine ⟨(decodeSix_sizes decoded).1, (decodeSix_sizes decoded).2,
    (decodeSix_success_iff raw).mp ⟨data, decoded⟩,
    (decodeSix_unique decoded).1, (decodeSix_unique decoded).2, ?_, ?_,
    (decodeSix_identities decoded).1, (decodeSix_identities decoded).2⟩
  · intro file
    obtain ⟨length, associated⟩ := decodeSix_training_spec decoded file
    refine ⟨length, ?_⟩
    intro record
    obtain ⟨identity, label, pixels⟩ := associated record
    refine ⟨identity, label, ?_⟩
    intro channel row column
    exact ⟨pixels channel row column, by rw [pixels channel row column, pixelScalar_value]⟩
  · obtain ⟨length, associated⟩ := decodeSix_test_spec decoded
    refine ⟨length, ?_⟩
    intro record
    obtain ⟨identity, label, pixels⟩ := associated record
    refine ⟨identity, label, ?_⟩
    intro channel row column
    exact ⟨pixels channel row column, by rw [pixels channel row column, pixelScalar_value]⟩

/-- Existing sample targets and evaluation labels consume the same returned records. -/
theorem decoded_consumers {raw : RawInput} {data : Dataset × Dataset}
    (decoded : decodeSix raw = .ok data) :
    (∀ position : Fin data.1.size,
      ((stream data.1).get position).input = (data.1.entry position).image ∧
      ((stream data.1).get position).target =
        ModernClassifierObjective.oneHotRow (data.1.entry position).label) ∧
    (∀ position : Fin data.2.size,
      let evaluation := evaluationSet data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
      evaluation.exampleId position = Nat.repr (50000 + position.val) ∧
      evaluation.target position = (data.2.entry position).label ∧
      ((stream data.2).get position).input = (data.2.entry position).image ∧
      ((stream data.2).get position).target =
        ModernClassifierObjective.oneHotRow (evaluation.target position)) := by
  refine ⟨fun _ => ⟨rfl, rfl⟩, ?_⟩
  intro position
  exact ⟨(decodeSix_identities decoded).2 position, rfl, rfl, rfl⟩

/-- Classification is inherited from the original failed file decoder. -/
theorem input_failure_reason {raw : RawInput} {failure : FileFailure}
    (failed : decodeSix raw = .error failure) :
    ((fileBytes raw failure.file).size ≠ recordBytes * recordsPerFile ∧
      failure.reason = .length (recordBytes * recordsPerFile) (fileBytes raw failure.file).size) ∨
    ∃ (length : (fileBytes raw failure.file).size = recordBytes * recordsPerFile)
      (record : Fin recordsPerFile),
      failure.reason = .invalidLabel record.val
        (labelByte (fileBytes raw failure.file) length record).toNat ∧
      10 ≤ (labelByte (fileBytes raw failure.file) length record).toNat ∧
      ∀ earlier : Fin recordsPerFile, earlier.val < record.val →
        (labelByte (fileBytes raw failure.file) length earlier).toNat < 10 :=
  decode_error (decodeSix_error failed)

section Adam

variable (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32)
  (lam : Binary32) (protocol : Protocol) (raw : RawInput) (generators : Generators)

/-- The decode and scheduled-call equations are conclusions of one whole return. -/
theorem adam_success (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32)))
    (returned : adam cfg setting lam protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size),
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧ result = ⟨data.2.size, actual⟩ :=
  decodeAndRun_success raw _ world finalWorld result returned

theorem adam_of_return {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld)
    (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size)
    (called : ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
        .ok (.ok actual) finalWorld) :
    adam cfg setting lam protocol raw generators world =
      .ok (.ok ⟨data.2.size, actual⟩) finalWorld :=
  decodeAndRun_of_return raw _ decoded world finalWorld actual called

/-- Whole-byte-input success supplies the original contents, the same continued
chronology, paired measurements and retained stop semantics. -/
theorem adam_return (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32)))
    (returned : adam cfg setting lam protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamPass cfg lam setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamStart protocol.trainBatchSize valid.2.2.1 cfg setting, generators)
          world actual finalWorld ∧
        actual.completed.map PassRecord.pass = List.range' 0 actual.completed.length ∧
        actual.completed.length ≤ protocol.passes ∧
        (∀ record : PassRecord data.2.size, record ∈ actual.completed →
          ∃ pass before after start finish,
            PassSuccess (adamStep cfg lam (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              pass before start record after finish ∧
            record.test = testAt protocol data.2 (test_nonempty decoded)
              (decodeSix_unique decoded).2 after.2.augmentation after.1 ∧
            record.trajectory = trajectoryLoss record.records ∧
            (record.records.map StepRecord.size).sum = 50000) ∧
        (∀ stop : Stop, actual.stopped = some stop →
          ∃ entryWorld, PassStopped
            (adamStep cfg lam (protocol.updates data.1.size) setting.learningRate)
            protocol data.1 stop.pass actual.lastComplete entryWorld stop.failure finalWorld) := by
  obtain ⟨data, decoded, actual, called, same⟩ :=
    adam_success cfg setting lam protocol raw generators world finalWorld result returned
  obtain ⟨valid, base, trace⟩ := ModernClassifierScheduledExperiment.adam_return
    cfg setting lam protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
    generators world finalWorld actual called
  have order := ModernClassifierScheduledExperiment.adam_order
    cfg setting lam protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
    generators world finalWorld actual called
  refine ⟨data, decoded, actual, decoded_contents decoded, same, called, valid, base, trace,
    order.1, order.2, ?_, ?_⟩
  · intro record member
    obtain ⟨pass, before, after, start, finish, success, test, loss, size⟩ :=
      ModernClassifierScheduledExperiment.adam_curve cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world finalWorld
        actual called record member
    exact ⟨pass, before, after, start, finish, success, test, loss,
      size.trans (decodeSix_sizes decoded).1⟩
  · intro stop stopped
    exact ModernClassifierScheduledExperiment.adam_stop cfg setting lam protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world finalWorld
      actual called stop stopped

theorem adam_testSize (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32)))
    (returned : adam cfg setting lam protocol raw generators world = .ok (.ok result) finalWorld) :
    result.testSize = 10000 := by
  obtain ⟨data, decoded, actual, _, same⟩ :=
    adam_success cfg setting lam protocol raw generators world finalWorld result returned
  exact (congrArg Result.testSize same).trans (decodeSix_sizes decoded).2

/-- The input-error branch calls neither the initializer nor the scheduled caller. -/
theorem adam_input_iff (world finalWorld : Void IO.RealWorld) (failure : FileFailure) :
    adam cfg setting lam protocol raw generators world =
      .ok (.error (.input failure)) finalWorld ↔
      decodeSix raw = .error failure ∧ finalWorld = world :=
  decodeAndRun_input_iff raw _ world finalWorld failure

theorem adam_input_reason (world finalWorld : Void IO.RealWorld) (failure : FileFailure)
    (returned : adam cfg setting lam protocol raw generators world =
      .ok (.error (.input failure)) finalWorld) :
    finalWorld = world ∧
      decode (fileBytes raw failure.file) recordsPerFile (fileStart failure.file) =
        .error failure.reason := by
  obtain ⟨failed, same⟩ :=
    (adam_input_iff cfg setting lam protocol raw generators world finalWorld failure).mp returned
  exact ⟨same, decodeSix_error failed⟩

theorem adam_configuration (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (returned : adam cfg setting lam protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data),
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.error failure) finalWorld :=
  decodeAndRun_configuration raw _ world finalWorld failure returned

theorem adam_of_configuration {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (called : ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
        .ok (.error failure) finalWorld) :
    adam cfg setting lam protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld :=
  decodeAndRun_of_configuration raw _ decoded world finalWorld failure called

theorem adam_no_uncaught (world finalWorld : Void IO.RealWorld) (error : IO.Error) :
    adam cfg setting lam protocol raw generators world ≠ .error error finalWorld :=
  decodeAndRun_no_uncaught raw _
    (fun train test nonempty unique => ModernClassifierScheduledExperiment.adam_no_uncaught
      cfg setting lam protocol train test nonempty unique generators) world finalWorld error

end Adam

section AdamW

variable (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
  (protocol : Protocol) (raw : RawInput) (generators : Generators)

theorem adamW_success (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32)))
    (returned : adamW cfg setting protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size),
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧ result = ⟨data.2.size, actual⟩ :=
  decodeAndRun_success raw _ world finalWorld result returned

theorem adamW_of_return {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld)
    (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size)
    (called : ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
        .ok (.ok actual) finalWorld) :
    adamW cfg setting protocol raw generators world =
      .ok (.ok ⟨data.2.size, actual⟩) finalWorld :=
  decodeAndRun_of_return raw _ decoded world finalWorld actual called

theorem adamW_return (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32)))
    (returned : adamW cfg setting protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamWPass cfg setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamWStart protocol.trainBatchSize valid.2.2.1 cfg setting, generators)
          world actual finalWorld ∧
        actual.completed.map PassRecord.pass = List.range' 0 actual.completed.length ∧
        actual.completed.length ≤ protocol.passes ∧
        (∀ record : PassRecord data.2.size, record ∈ actual.completed →
          ∃ pass before after start finish,
            PassSuccess (adamWStep cfg (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              pass before start record after finish ∧
            record.test = testAt protocol data.2 (test_nonempty decoded)
              (decodeSix_unique decoded).2 after.2.augmentation after.1 ∧
            record.trajectory = trajectoryLoss record.records ∧
            (record.records.map StepRecord.size).sum = 50000) ∧
        (∀ stop : Stop, actual.stopped = some stop →
          ∃ entryWorld, PassStopped
            (adamWStep cfg (protocol.updates data.1.size) setting.learningRate)
            protocol data.1 stop.pass actual.lastComplete entryWorld stop.failure finalWorld) := by
  obtain ⟨data, decoded, actual, called, same⟩ :=
    adamW_success cfg setting protocol raw generators world finalWorld result returned
  obtain ⟨valid, base, trace⟩ := ModernClassifierScheduledExperiment.adamW_return
    cfg setting protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
    generators world finalWorld actual called
  have order := ModernClassifierScheduledExperiment.adamW_order
    cfg setting protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
    generators world finalWorld actual called
  refine ⟨data, decoded, actual, decoded_contents decoded, same, called, valid, base, trace,
    order.1, order.2, ?_, ?_⟩
  · intro record member
    obtain ⟨pass, before, after, start, finish, success, test, loss, size⟩ :=
      ModernClassifierScheduledExperiment.adamW_curve cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world finalWorld
        actual called record member
    exact ⟨pass, before, after, start, finish, success, test, loss,
      size.trans (decodeSix_sizes decoded).1⟩
  · intro stop stopped
    exact ModernClassifierScheduledExperiment.adamW_stop cfg setting protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world finalWorld
      actual called stop stopped

theorem adamW_testSize (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32)))
    (returned : adamW cfg setting protocol raw generators world = .ok (.ok result) finalWorld) :
    result.testSize = 10000 := by
  obtain ⟨data, decoded, actual, _, same⟩ :=
    adamW_success cfg setting protocol raw generators world finalWorld result returned
  exact (congrArg Result.testSize same).trans (decodeSix_sizes decoded).2

theorem adamW_input_iff (world finalWorld : Void IO.RealWorld) (failure : FileFailure) :
    adamW cfg setting protocol raw generators world =
      .ok (.error (.input failure)) finalWorld ↔
      decodeSix raw = .error failure ∧ finalWorld = world :=
  decodeAndRun_input_iff raw _ world finalWorld failure

theorem adamW_input_reason (world finalWorld : Void IO.RealWorld) (failure : FileFailure)
    (returned : adamW cfg setting protocol raw generators world =
      .ok (.error (.input failure)) finalWorld) :
    finalWorld = world ∧
      decode (fileBytes raw failure.file) recordsPerFile (fileStart failure.file) =
        .error failure.reason := by
  obtain ⟨failed, same⟩ :=
    (adamW_input_iff cfg setting protocol raw generators world finalWorld failure).mp returned
  exact ⟨same, decodeSix_error failed⟩

theorem adamW_configuration (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (returned : adamW cfg setting protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data),
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.error failure) finalWorld :=
  decodeAndRun_configuration raw _ world finalWorld failure returned

theorem adamW_of_configuration {data : Dataset × Dataset} (decoded : decodeSix raw = .ok data)
    (world finalWorld : Void IO.RealWorld) (failure : ConfigurationFailure)
    (called : ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
      (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
        .ok (.error failure) finalWorld) :
    adamW cfg setting protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld :=
  decodeAndRun_of_configuration raw _ decoded world finalWorld failure called

theorem adamW_no_uncaught (world finalWorld : Void IO.RealWorld) (error : IO.Error) :
    adamW cfg setting protocol raw generators world ≠ .error error finalWorld :=
  decodeAndRun_no_uncaught raw _
    (fun train test nonempty unique => ModernClassifierScheduledExperiment.adamW_no_uncaught
      cfg setting protocol train test nonempty unique generators) world finalWorld error

end AdamW

end ModernClassifierCifarExperiment
