import ModernClassifierCifarExperiment
import ModernClassifierCifarInputChecks

/-!
Structural checks of the actual byte-input entry functions. The existing small
synthetic decoder evidence is reused; no full designated input or classifier is
evaluated. Success checks begin with an actual whole-entry return equation and
retain the scheduled caller's fields, including unsuccessful measurements and
stops after completed passes. These equations do not assert that an execution occurred.
-/

namespace ModernClassifierCifarExperimentChecks

open ModernClassifierCifarInput
open ModernClassifierLabelledData (Dataset)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierScheduledExperiment (Protocol Generators Carried RunResult PassRecord
  ConfigurationFailure)
open ModernClassifierCifarExperiment

private def emptyInput : RawInput :=
  { training := fun _ => ByteArray.empty, test := ByteArray.empty }

/-- The first file fails before any later file, initializer or training call. -/
theorem adam_first_file (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol)
    (generators : Generators) (world : Void IO.RealWorld) :
    adam cfg setting lam protocol emptyInput generators world =
      .ok (.error (.input ⟨.training 0, .length 30730000 0⟩)) world :=
  (adam_input_iff cfg setting lam protocol emptyInput generators world world _).mpr
    ⟨ModernClassifierCifarInputChecks.designated_missing_first_file, rfl⟩

theorem adamW_first_file (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol)
    (generators : Generators) (world : Void IO.RealWorld) :
    adamW cfg setting protocol emptyInput generators world =
      .ok (.error (.input ⟨.training 0, .length 30730000 0⟩)) world :=
  (adamW_input_iff cfg setting protocol emptyInput generators world world _).mpr
    ⟨ModernClassifierCifarInputChecks.designated_missing_first_file, rfl⟩

/-- Reuse the decoder's actual three-record fixture. Its generic success cannot
weaken the designated 10000-record file requirement of either entry function. -/
theorem small_fixture_not_designated (cfg : ModernShakeClassifier.ClassifierConfig)
    (adamSetting : AdamSetting Binary32) (adamWSetting : AdamWSetting Binary32)
    (lam : Binary32) (protocol : Protocol) (generators : Generators)
    (world : Void IO.RealWorld) :
    ∃ (raw : RawInput) (small : Dataset),
      decode (raw.training 0) 3 41 = .ok small ∧
      decodeSix raw = .error ⟨.training 0, .length 30730000 9219⟩ ∧
      adam cfg adamSetting lam protocol raw generators world =
        .ok (.error (.input ⟨.training 0, .length 30730000 9219⟩)) world ∧
      adamW cfg adamWSetting protocol raw generators world =
        .ok (.error (.input ⟨.training 0, .length 30730000 9219⟩)) world := by
  have fixture : ∃ (bytes : ByteArray) (small : Dataset),
      decode bytes 3 41 = .ok small ∧
      decodeFile (.training 0) bytes 0 = .error ⟨.training 0, .length 30730000 9219⟩ :=
    ⟨_, _, ModernClassifierCifarInputChecks.fixture_decoded,
      ModernClassifierCifarInputChecks.generic_fixture_not_designated_file⟩
  obtain ⟨bytes, small, decoded, first⟩ := fixture
  let raw : RawInput := { training := fun _ => bytes, test := ByteArray.empty }
  have failed : decodeSix raw = .error ⟨.training 0, .length 30730000 9219⟩ := by
    simp only [decodeSix, raw, first]
    rfl
  exact ⟨raw, small, decoded, failed,
    (adam_input_iff cfg adamSetting lam protocol raw generators world world _).mpr ⟨failed, rfl⟩,
    (adamW_input_iff cfg adamWSetting protocol raw generators world world _).mpr ⟨failed, rfl⟩⟩

/-- Every input error preserves the supplied world and the original file's decoder return. -/
theorem adam_input_world (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (failure : FileFailure)
    (returned : adam cfg setting lam protocol raw generators world =
      .ok (.error (.input failure)) finalWorld) :
    finalWorld = world ∧
      decode (fileBytes raw failure.file) recordsPerFile (fileStart failure.file) =
        .error failure.reason :=
  adam_input_reason cfg setting lam protocol raw generators world finalWorld failure returned

theorem adamW_input_world (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (failure : FileFailure)
    (returned : adamW cfg setting protocol raw generators world =
      .ok (.error (.input failure)) finalWorld) :
    finalWorld = world ∧
      decode (fileBytes raw failure.file) recordsPerFile (fileStart failure.file) =
        .error failure.reason :=
  adamW_input_reason cfg setting protocol raw generators world finalWorld failure returned

/-- The actual Adam return preserves the complete prefix, continued state,
stop payload and both measurement channels, without selecting successful numbers. -/
theorem adam_actual_fields (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32)))
    (returned : adam cfg setting lam protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size),
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧
      result.testSize = 10000 ∧
      HEq result.run.completed actual.completed ∧
      result.run.lastComplete = actual.lastComplete ∧
      result.run.stopped = actual.stopped ∧
      HEq (result.run.completed.map fun record => (record.test, record.trajectory))
        (actual.completed.map fun record => (record.test, record.trajectory)) := by
  obtain ⟨data, decoded, actual, called, same⟩ :=
    adam_success cfg setting lam protocol raw generators world finalWorld result returned
  subst result
  exact ⟨data, decoded, actual, called, (decodeSix_sizes decoded).2, HEq.rfl, rfl, rfl, HEq.rfl⟩

theorem adamW_actual_fields (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32)))
    (returned : adamW cfg setting protocol raw generators world = .ok (.ok result) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size),
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.ok actual) finalWorld ∧
      result.testSize = 10000 ∧
      HEq result.run.completed actual.completed ∧
      result.run.lastComplete = actual.lastComplete ∧
      result.run.stopped = actual.stopped ∧
      HEq (result.run.completed.map fun record => (record.test, record.trajectory))
        (actual.completed.map fun record => (record.test, record.trajectory)) := by
  obtain ⟨data, decoded, actual, called, same⟩ :=
    adamW_success cfg setting protocol raw generators world finalWorld result returned
  subst result
  exact ⟨data, decoded, actual, called, (decodeSix_sizes decoded).2, HEq.rfl, rfl, rfl, HEq.rfl⟩

/-- A configuration error is an actual scheduled-caller error on decoded contents. -/
theorem adam_configuration_payload (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (failure : ConfigurationFailure)
    (returned : adam cfg setting lam protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data),
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.error failure) finalWorld :=
  adam_configuration cfg setting lam protocol raw generators world finalWorld failure returned

theorem adamW_configuration_payload (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol)
    (raw : RawInput) (generators : Generators) (world finalWorld : Void IO.RealWorld)
    (failure : ConfigurationFailure)
    (returned : adamW cfg setting protocol raw generators world =
      .ok (.error (.configuration failure)) finalWorld) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data),
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2 generators world =
          .ok (.error failure) finalWorld :=
  adamW_configuration cfg setting protocol raw generators world finalWorld failure returned

/-- No input error can be relabelled as a caller configuration error. -/
theorem failure_kinds_distinct (input : FileFailure) (configuration : ConfigurationFailure) :
    Failure.input input ≠ Failure.configuration configuration := by
  intro equal
  cases equal

/-! Dependencies are requested for the actual entries and their whole-return results. -/
#print axioms ModernClassifierCifarExperiment.adam
#print axioms ModernClassifierCifarExperiment.adamW
#print axioms test_nonempty
#print axioms decoded_contents
#print axioms decoded_consumers
#print axioms input_failure_reason
#print axioms adam_success
#print axioms adamW_success
#print axioms adam_return
#print axioms adamW_return
#print axioms adam_of_return
#print axioms adamW_of_return
#print axioms adam_input_iff
#print axioms adamW_input_iff
#print axioms adam_configuration
#print axioms adamW_configuration
#print axioms adam_no_uncaught
#print axioms adamW_no_uncaught
#print axioms adam_first_file
#print axioms adamW_first_file
#print axioms small_fixture_not_designated
#print axioms adam_actual_fields
#print axioms adamW_actual_fields
#print axioms adam_configuration_payload
#print axioms adamW_configuration_payload
#print axioms failure_kinds_distinct

end ModernClassifierCifarExperimentChecks
