import ModernClassifierExecutionEvidence
import ModernClassifierFixture
import ModernClassifierCifarInputChecks

/-!
Bounded logical checks. Synthetic identities are not authenticated artifacts.
Synthetic pass records below test projection and failure retention only; they
are not successful-training witnesses. The actual-call example is deliberately
an input failure, established from the existing six-file decoder theorem.
-/

namespace ModernClassifierExecutionEvidenceChecks

open ModernClassifierExecutionEvidence
open ModernClassifierScheduledExperiment
open ModernClassifierPairedComparison
open ModernClassifierCifarInput (RawInput)
open ModernClassifierEvaluation (Binary32)

private def program : ProgramIdentity where
  projectSources := "synthetic-project-manifest"
  dependencySources := "synthetic-dependency-manifest"
  torchLeanRevision := "1c08e752b722e3fd331bb487253ec5880ca0703c"
  floatLibRevision := "1f5771b3e36a98f17fcac2c6d76aaa024b36aa37"
  mathlibRevision := "ffbfefaec67d01d561affd800125a281db8bb7f3"
  compatibilityPatch := "synthetic-patch"
  leanToolchain := "leanprover/lean4:v4.34.0-rc1"
  compilerAndBuild := "synthetic-build"
  executable := "synthetic-executable"

private def environment : Environment :=
  ⟨"synthetic-os", "synthetic-architecture", "synthetic-hardware", "synthetic-runtime",
    "synthetic-storage", "synthetic-operation-manifest", "synthetic-process"⟩

private def raw : RawInput := ⟨fun _ => ByteArray.empty, ByteArray.empty⟩
private def generators : Generators := ⟨⟨11, 0⟩, 19, ⟨23, 0⟩⟩

private def designated : Designation .adam where
  instanceId := "execution-a"
  outputId := "output-a"
  program := program
  environment := environment
  configuration := ModernClassifierFixture.fixtureConfig
  setting := (⟨Scalar.one, Scalar.half, Scalar.half, Scalar.one⟩, Scalar.half)
  protocol := ⟨3, 2, 2, "train", "test"⟩
  input := raw
  generators := generators
  measurement := .trajectoryLossAndTop1Fraction
  selection := .allCompletedPasses

private def designatedW : Designation .adamW where
  instanceId := "execution-b"
  outputId := "output-b"
  program := designated.program
  environment := designated.environment
  configuration := designated.configuration
  setting := ⟨Scalar.one, Scalar.half, Scalar.half, Scalar.half, Scalar.one⟩
  protocol := designated.protocol
  input := designated.input
  generators := ⟨⟨101, 0⟩, 103, ⟨107, 0⟩⟩
  measurement := .trajectoryLossAndTop1Fraction
  selection := .allCompletedPasses

private def inputFailure : ModernClassifierCifarExperiment.Failure :=
  .input ⟨.training 0, .length 30730000 0⟩

private def supplied : Supplied .adam :=
  ⟨designated, .application (.error inputFailure)⟩

private theorem identified : Identified designated := by
  unfold Identified
  decide +kernel

theorem typed_record_importable : Importable designated supplied :=
  ⟨rfl, ⟨rfl, rfl⟩, identified⟩

theorem typed_record_accepted : ∃ imported, importRecord designated (some supplied) = .ok imported :=
  (importRecord_domain designated supplied).2 typed_record_importable

theorem missing_record_rejected :
    importRecord designated none = .error .missingRecord := rfl

theorem missing_output_identity_rejected :
    importRecord { designated with outputId := "" }
      (some ⟨{ designated with outputId := "" }, .application (.error inputFailure)⟩) =
      .error .designationOrPolicy := by
  apply importRecord_rejects_identity
  intro h
  exact h.2.1 rfl

/-- This is a proof of an actual input-failure call equation, not training. -/
theorem actual_input_failure (world : Void IO.RealWorld) :
    Production supplied world world supplied.evidence := by
  constructor
  · exact (ModernClassifierCifarExperiment.adam_input_iff
      designated.configuration designated.setting.1 designated.setting.2 designated.protocol
      designated.input designated.generators world world _).2
        ⟨ModernClassifierCifarInputChecks.designated_missing_first_file, rfl⟩
  · rfl

theorem input_failure_not_measurement : measure supplied = .error supplied.evidence := rfl

theorem changed_program_rejected :
    importRecord { designated with program := { program with executable := "changed-executable" } }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.program.executable) equal
  change "synthetic-executable" = "changed-executable" at impossible
  exact (by decide : "synthetic-executable" ≠ "changed-executable") impossible

theorem changed_environment_rejected :
    importRecord { designated with environment := { environment with runtime := "changed-runtime" } }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.environment.runtime) equal
  change "synthetic-runtime" = "changed-runtime" at impossible
  exact (by decide : "synthetic-runtime" ≠ "changed-runtime") impossible

private def changedInput : RawInput :=
  { raw with test := ⟨#[1]⟩ }

theorem changed_input_contents_rejected :
    importRecord { designated with input := changedInput } (some supplied) =
      .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.input.test.size) equal
  change 0 = 1 at impossible
  cases impossible

theorem changed_configuration_rejected :
    importRecord { designated with protocol := { designated.protocol with passes := 4 } }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.protocol.passes) equal
  change 3 = 4 at impossible
  cases impossible

theorem changed_initializer_rejected :
    importRecord { designated with configuration := { designated.configuration with
      stem := { designated.configuration.stem with seed := 1 } } }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.configuration.stem.seed) equal
  change 0 = 1 at impossible
  cases impossible

theorem changed_coefficient_rejected :
    importRecord (entry := .adam)
      { designated with setting := (designated.setting.1, Scalar.one) }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => Scalar.word d.setting.2) equal
  have different : Scalar.word (designated.setting.2) ≠ Scalar.word Scalar.one := by
    decide +kernel
  exact different impossible

theorem changed_generator_rejected :
    importRecord { designated with generators := { generators with shuffle := 29 } }
      (some supplied) = .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.generators.shuffle) equal
  change 19 = 29 at impossible
  cases impossible

theorem changed_output_designation_rejected :
    importRecord { designated with outputId := "different-output" } (some supplied) =
      .error .designationOrPolicy := by
  apply importRecord_rejects
  intro equal
  have impossible := congrArg (fun d : Designation .adam => d.outputId) equal
  change "output-a" = "different-output" at impossible
  exact (by decide : "output-a" ≠ "different-output") impossible

theorem incompatible_measurement_rejected :
    importRecord { designated with measurement := .trajectoryLossAndTop1Percent } (some supplied) =
      .error .designationOrPolicy := by
  apply importRecord_rejects_policy
  intro h
  cases h.1

theorem incompatible_selection_rejected :
    importRecord { designated with selection := .gridMinimum } (some supplied) =
      .error .designationOrPolicy := by
  apply importRecord_rejects_policy
  intro h
  cases h.2

theorem distinct_generators_explicit :
    Compatible .separatelyDesignated designated designatedW ∧
      ¬ Compatible .sameInitialStates designated designatedW := by
  constructor
  · exact ⟨rfl, rfl, rfl, rfl, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, True.intro, by decide⟩
  · intro h
    have equal : designated.generators = designatedW.generators := h.2.2.2.2.2.2.2.1
    have impossible := congrArg (fun g : Generators => g.augmentation.seed) equal
    change 11 = 101 at impossible
    cases impossible

theorem incompatible_pair_measurement :
    ¬ Compatible .separatelyDesignated designated
      { designatedW with measurement := .finalModelLossAndTop1Fraction } := by
  intro h
  have impossible := h.2.2.2.2.2.2.1.1
  cases impossible

theorem incompatible_pair_selection :
    ¬ Compatible .separatelyDesignated designated
      { designatedW with selection := .repeatedRunMean } := by
  intro h
  have impossible := h.2.2.2.2.2.2.1.2
  cases impossible

private def good (pass : Nat) (loss error : Rat) : PassRecord 1 :=
  ⟨pass, pass, [0], [], generators, generators, .ok error, .ok ([⟨1, loss⟩], loss)⟩

private def stop : Stop :=
  ⟨9, .preparation ⟨11, 6⟩ (.batching "synthetic preparation failure")⟩

private def stoppedRun : RunResult Unit 1 :=
  ⟨[good 7 2 (1 / 2), good 8 3 (1 / 4)], (), some stop⟩

theorem stopped_prefix_not_complete :
    (extract stoppedRun).outcome = .ok [(2, 1 / 2), (3, 1 / 4)] ∧
      (extract stoppedRun).source.completed.map PassRecord.pass = [7, 8] ∧
      ¬ CompleteHorizon 2 stoppedRun ∧ ¬ CompleteHorizon 3 stoppedRun :=
  ⟨rfl, rfl, stopped_not_complete stoppedRun stop rfl,
    stopped_not_complete stoppedRun stop rfl⟩

private def bad : PassRecord 1 :=
  { good 42 4 (1 / 8) with trajectory := .error (.record 3 .nonfiniteLoss) }

private def rejected : RunResult Unit 1 :=
  ⟨[good 7 2 (1 / 2), bad, good 43 5 (1 / 16)], (), some stop⟩

theorem measurement_failure_retains_prefix_and_pass :
    ∃ failure : ExtractionFailure 1,
      (extract rejected).outcome = .error failure ∧
      failure.position = 1 ∧ failure.record.pass = 42 ∧
      failure.«prefix» = [(2, 1 / 2)] ∧
      failure.record.trajectory = .error (.record 3 .nonfiniteLoss) ∧
      failure.record.test = .ok (1 / 8) ∧ (extract rejected).source.stopped = some stop :=
  ⟨⟨1, bad, [(2, 1 / 2)]⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Equal numerical outputs do not identify executions. This is a structural
counterexample, not a witness that either synthetic result was produced. -/
theorem equal_numbers_distinct_execution_identities :
    ∃ (first second : Designation .adam) (left right : List Values),
      first.instanceId ≠ second.instanceId ∧ left = right ∧ first ≠ second := by
  refine ⟨designated, { designated with instanceId := "execution-c" },
    [(2, 1 / 2)], [(2, 1 / 2)], ?_, rfl, ?_⟩
  · decide +kernel
  · intro equal
    have impossible := congrArg (fun d : Designation .adam => d.instanceId) equal
    change "execution-a" = "execution-c" at impossible
    exact (by decide : "execution-a" ≠ "execution-c") impossible

theorem supplied_outcome_not_inferred_from_identity :
    ∃ first second : Supplied .adam,
      ∃ same : first.designation = second.designation,
        cast (congrArg (fun d : Designation .adam => Projection d) same) first.evidence ≠
          second.evidence := by
  let second : Supplied .adam :=
    ⟨designated, .application (.error (.configuration (.domain 0 0 0 0)))⟩
  refine ⟨supplied, second, rfl, ?_⟩
  intro equal
  cases equal

private def fabricated : Supplied .adam :=
  ⟨designated, .application (.error (.configuration (.domain 0 0 0 0)))⟩

/-- A different returned payload is incompatible with the actual known decoder
failure even when every designation string is left unchanged. -/
theorem substituted_output_not_produced (world finalWorld : Void IO.RealWorld) :
    ¬ Production fabricated world finalWorld fabricated.evidence := by
  intro produced
  have actual := (actual_input_failure world).1
  have wrong := produced.1
  change call designated world = .ok (.error inputFailure) world at actual
  change call designated world =
    .ok (.error (.configuration (.domain 0 0 0 0))) finalWorld at wrong
  rw [actual] at wrong
  cases wrong

private def anotherDesignation : Designation .adam :=
  { designated with instanceId := "execution-c", outputId := "output-c" }

private def anotherSupplied : Supplied .adam :=
  ⟨anotherDesignation, .application (.error inputFailure)⟩

theorem equal_payloads_distinct_instances_importable :
    Importable designated supplied ∧ Importable anotherDesignation anotherSupplied ∧
      supplied.designation.instanceId ≠ anotherSupplied.designation.instanceId := by
  exact ⟨typed_record_importable,
    ⟨rfl, ⟨rfl, rfl⟩, by unfold Identified; decide +kernel⟩, by decide⟩

#print axioms ModernClassifierExecutionEvidence.importRecord_domain
#print axioms ModernClassifierExecutionEvidence.importRecord_preserves
#print axioms ModernClassifierExecutionEvidence.adam_measurement
#print axioms ModernClassifierExecutionEvidence.adamW_measurement
#print axioms ModernClassifierExecutionEvidence.paired_comparison
#print axioms actual_input_failure
#print axioms changed_input_contents_rejected
#print axioms substituted_output_not_produced
#print axioms stopped_prefix_not_complete

end ModernClassifierExecutionEvidenceChecks
