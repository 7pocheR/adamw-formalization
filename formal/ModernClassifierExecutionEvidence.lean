import ModernClassifierPairedComparison

/-!
Typed supplied execution records for the designated modern byte-entry calls.
The importer is a logical, proof-checkable specification over complete typed
records, not a byte parser. In particular equality of a complete configuration
is not approximated by equality of a name or hash. Physical authentication and
agreement of consumed native operations with their logical definitions are
external obligations, documented in modern-classifier-execution-evidence.md.
-/

namespace ModernClassifierExecutionEvidence

open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierScheduledExperiment
open ModernClassifierCifarInput (RawInput)
open ModernClassifierCifarExperiment (Result)
open ModernClassifierPairedComparison
open ModernClassifierTrajectoryLoss (LossMeaning)
open AdamW.ReportedPaired

/-- Both constructors designate the imported Lean/TorchLean calls. -/
inductive Entry where
  | adam
  | adamW
  deriving DecidableEq, Repr

/-- Source manifests identify working contents, including local compatibility
changes. Revision strings alone do not identify a dirty source tree. -/
structure ProgramIdentity where
  projectSources : String
  dependencySources : String
  torchLeanRevision : String
  floatLibRevision : String
  mathlibRevision : String
  compatibilityPatch : String
  leanToolchain : String
  compilerAndBuild : String
  executable : String
  deriving DecidableEq, Repr

/-- These identities require external resolution to the actual environment.
The operation contract must cover this particular backend and storage. -/
structure Environment where
  operatingSystem : String
  architecture : String
  hardware : String
  runtime : String
  backendAndStorage : String
  nativeOperations : String
  processConfiguration : String
  deriving DecidableEq, Repr

inductive Measurement where
  | trajectoryLossAndTop1Fraction
  | finalModelLossAndTop1Fraction
  | trajectoryLossAndTop1Percent
  deriving DecidableEq, Repr

inductive Selection where
  | allCompletedPasses
  | completeHorizon
  | gridMinimum
  | repeatedRunMean
  deriving DecidableEq, Repr

/-- The coefficient convention is part of the constructor, not a free label.
Adam uses the supplied coupled direction coefficient; AdamW uses the library's
learning-rate-times-weight-decay convention. -/
def Setting : Entry → Type
  | .adam => AdamSetting Binary32 × Binary32
  | .adamW => AdamWSetting Binary32

structure Designation (entry : Entry) where
  instanceId : String
  outputId : String
  program : ProgramIdentity
  environment : Environment
  configuration : ModernShakeClassifier.ClassifierConfig
  setting : Setting entry
  protocol : Protocol
  input : RawInput
  generators : Generators
  measurement : Measurement
  selection : Selection

/-- Ordered interchange words of the actual arguments, including signed zeros
and exceptional values. No decimal coordinate or tolerance is substituted. -/
def Designation.words : {entry : Entry} → Designation entry → List Nat
  | .adam, d => [Scalar.word d.setting.1.learningRate, Scalar.word d.setting.1.beta1,
      Scalar.word d.setting.1.beta2, Scalar.word d.setting.1.epsilon, Scalar.word d.setting.2]
  | .adamW, d => [Scalar.word d.setting.learningRate, Scalar.word d.setting.beta1,
      Scalar.word d.setting.beta2, Scalar.word d.setting.epsilon, Scalar.word d.setting.weightDecay]

/-- Required identity fields are present, with the adopted dependency pins.
These checks do not authenticate the referred contents or process. -/
def Identified {entry : Entry} (d : Designation entry) : Prop :=
  d.instanceId ≠ "" ∧ d.outputId ≠ "" ∧
  d.program.projectSources ≠ "" ∧ d.program.dependencySources ≠ "" ∧
  d.program.torchLeanRevision = "1c08e752b722e3fd331bb487253ec5880ca0703c" ∧
  d.program.floatLibRevision = "1f5771b3e36a98f17fcac2c6d76aaa024b36aa37" ∧
  d.program.mathlibRevision = "ffbfefaec67d01d561affd800125a281db8bb7f3" ∧
  d.program.leanToolchain = "leanprover/lean4:v4.34.0-rc1" ∧
  d.program.compatibilityPatch ≠ "" ∧ d.program.compilerAndBuild ≠ "" ∧
  d.program.executable ≠ "" ∧ d.environment.operatingSystem ≠ "" ∧
  d.environment.architecture ≠ "" ∧ d.environment.hardware ≠ "" ∧
  d.environment.runtime ≠ "" ∧ d.environment.backendAndStorage ≠ "" ∧
  d.environment.nativeOperations ≠ "" ∧ d.environment.processConfiguration ≠ ""

def State : {entry : Entry} → Designation entry → Type
  | .adam, d => Carried d.configuration (AdamFamily Binary32)
  | .adamW, d => Carried d.configuration (AdamWFamily Binary32)

/-- No network function or replacement program is accepted as an argument. -/
def call : {entry : Entry} → (d : Designation entry) →
    IO (Except ModernClassifierCifarExperiment.Failure (Result (State d)))
  | .adam, d => ModernClassifierCifarExperiment.adam d.configuration d.setting.1 d.setting.2
      d.protocol d.input d.generators
  | .adamW, d => ModernClassifierCifarExperiment.adamW d.configuration d.setting
      d.protocol d.input d.generators

inductive Returned {entry : Entry} (d : Designation entry) where
  | ioFailure (original : IO.Error)
  | application (outcome : Except ModernClassifierCifarExperiment.Failure (Result (State d)))

def Returned.toOut {entry : Entry} {d : Designation entry} (returned : Returned d)
    (world : Void IO.RealWorld) :
    EST.Out IO.Error IO.RealWorld (Except ModernClassifierCifarExperiment.Failure (Result (State d))) :=
  match returned with
  | .ioFailure original => .error original world
  | .application outcome => .ok outcome world

inductive Projection {entry : Entry} (d : Designation entry) where
  | ioFailure (original : IO.Error)
  | application (outcome : Except ModernClassifierCifarExperiment.Failure
      (Sigma (Extraction (State d))))

def project {entry : Entry} {d : Designation entry} : Returned d → Projection d
  | .ioFailure original => .ioFailure original
  | .application outcome => .application (extractOutcome outcome)

/-- A complete supplied typed record. No field has a default. The result is
indexed by the same configuration and method as the designated call. -/
structure Supplied (entry : Entry) where
  designation : Designation entry
  returned : Returned designation

def Supplied.evidence {entry : Entry} (s : Supplied entry) : Projection s.designation :=
  project s.returned

/-- Precise logical production relation. Its first conjunct is the actual
call equation; the second relates the consumed projection to that SAME return.
It is not an assertion that the physical process has been authenticated. -/
def Production {entry : Entry} (s : Supplied entry)
    (world finalWorld : Void IO.RealWorld) (evidence : Projection s.designation) : Prop :=
  call s.designation world = s.returned.toOut finalWorld ∧ project s.returned = evidence

def Supported {entry : Entry} (d : Designation entry) : Prop :=
  d.measurement = .trajectoryLossAndTop1Fraction ∧ d.selection = .allCompletedPasses

instance {entry : Entry} (d : Designation entry) : Decidable (Supported d) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Exact designation equality includes all six byte contents, all word-valued
settings, every initializer field and the three distinct initial generators. -/
def Importable {entry : Entry} (expected : Designation entry) (s : Supplied entry) : Prop :=
  s.designation = expected ∧ Supported expected ∧ Identified expected

structure Imported {entry : Entry} (expected : Designation entry) where
  source : Supplied entry
  accepted : Importable expected source

inductive ImportFailure where
  | missingRecord
  | designationOrPolicy
  deriving DecidableEq, Repr

/-- The accepted first domain is typed records and checked equality proofs.
Classical equality is used because the imported configuration contains finite
functions and host Floats. This definition is not an executable wire decoder. -/
noncomputable def importRecord {entry : Entry} (expected : Designation entry) :
    Option (Supplied entry) → Except ImportFailure (Imported expected)
  | none => .error .missingRecord
  | some s => by
      classical
      exact if h : Importable expected s then .ok ⟨s, h⟩ else .error .designationOrPolicy

theorem importRecord_domain {entry : Entry} (expected : Designation entry) (s : Supplied entry) :
    (∃ imported, importRecord expected (some s) = .ok imported) ↔ Importable expected s := by
  classical
  simp only [importRecord]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => ⟨⟨s, h⟩, rfl⟩⟩
  · simp [h]

/-- Import preserves the ENTIRE source, so all consumed fields and all failure
payloads are preserved, including fields no current quantity consumes. -/
theorem importRecord_preserves {entry : Entry} {expected : Designation entry}
    {s : Supplied entry} {imported : Imported expected}
    (success : importRecord expected (some s) = .ok imported) :
    imported.source = s := by
  classical
  simp only [importRecord] at success
  split_ifs at success with h
  · have same := Except.ok.inj success
    exact congrArg Imported.source same.symm

theorem importRecord_rejects {entry : Entry} (expected : Designation entry) (s : Supplied entry)
    (different : s.designation ≠ expected) :
    importRecord expected (some s) = .error .designationOrPolicy := by
  classical
  simp [importRecord, Importable, different]

theorem importRecord_rejects_policy {entry : Entry} (expected : Designation entry)
    (s : Supplied entry) (unsupported : ¬ Supported expected) :
    importRecord expected (some s) = .error .designationOrPolicy := by
  classical
  simp [importRecord, Importable, unsupported]

theorem importRecord_rejects_identity {entry : Entry} (expected : Designation entry)
    (s : Supplied entry) (unidentified : ¬ Identified expected) :
    importRecord expected (some s) = .error .designationOrPolicy := by
  classical
  simp [importRecord, Importable, unidentified]

theorem Imported.designation {entry : Entry} {expected : Designation entry}
    (imported : Imported expected) : imported.source.designation = expected :=
  imported.accepted.1

theorem Imported.input_contents {entry : Entry} {expected : Designation entry}
    (imported : Imported expected) :
    (∀ i, imported.source.designation.input.training i = expected.input.training i) ∧
      imported.source.designation.input.test = expected.input.test := by
  rw [imported.designation]
  exact ⟨fun _ => rfl, rfl⟩

theorem Imported.configuration_fields {entry : Entry} {expected : Designation entry}
    (imported : Imported expected) :
    imported.source.designation.configuration = expected.configuration ∧
      imported.source.designation.setting = expected.setting ∧
      imported.source.designation.words = expected.words ∧
      imported.source.designation.protocol = expected.protocol ∧
      imported.source.designation.generators = expected.generators := by
  rw [imported.designation]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Success is constructed only by inspecting the unchanged returned result
and the existing extractor. It does not certify production. -/
structure Measured {entry : Entry} (s : Supplied entry) where
  result : Result (State s.designation)
  values : List Values
  returned : s.returned = .application (.ok result)
  extracted : (extractEntry result).outcome = .ok values

/-- Failure returns the complete evidence projection, retaining its source,
original failed pass, channel failures and successful prefix. -/
def measure {entry : Entry} (s : Supplied entry) :
    Except (Projection s.designation) (Measured s) :=
  match hr : s.returned with
  | .ioFailure _ => .error s.evidence
  | .application (.error _) => .error s.evidence
  | .application (.ok result) =>
      match he : (extractEntry result).outcome with
      | .error _ => .error s.evidence
      | .ok values => .ok ⟨result, values, hr, he⟩

theorem measure_domain {entry : Entry} (s : Supplied entry) :
    (∃ m, measure s = .ok m) ↔
      ∃ result values, s.returned = .application (.ok result) ∧
        (extractEntry result).outcome = .ok values := by
  constructor
  · rintro ⟨m, _⟩
    exact ⟨m.result, m.values, m.returned, m.extracted⟩
  · rintro ⟨result, values, returned, extracted⟩
    refine ⟨⟨result, values, returned, extracted⟩, ?_⟩
    unfold measure
    split
    · rename_i original hr
      rw [returned] at hr
      cases hr
    · rename_i failure hr
      rw [returned] at hr
      cases hr
    · rename_i found hr
      have same : found = result :=
        Except.ok.inj (Returned.application.inj (hr.symm.trans returned))
      subst found
      split
      · rename_i failure he
        rw [extracted] at he
        cases he
      · rename_i found he
        have same : found = values := Except.ok.inj (he.symm.trans extracted)
        subst found
        rfl

theorem Measured.return_equation {entry : Entry} {s : Supplied entry} (m : Measured s)
    {world finalWorld : Void IO.RealWorld}
    (produced : Production s world finalWorld s.evidence) :
    call s.designation world = .ok (.ok m.result) finalWorld := by
  have returned := produced.1
  rw [m.returned] at returned
  exact returned

theorem Measured.projection {entry : Entry} {s : Supplied entry} (m : Measured s) :
    s.evidence = .application (.ok ⟨m.result.testSize, extractEntry m.result⟩) := by
  simp only [Supplied.evidence, m.returned, project, extractOutcome]

theorem Measured.retains_source {entry : Entry} {s : Supplied entry} (m : Measured s) :
    (extractEntry m.result).source = m.result.run ∧
      (extractEntry m.result).source.stopped = m.result.run.stopped ∧
      (extractEntry m.result).source.lastComplete = m.result.run.lastComplete ∧
      m.values.length = m.result.run.completed.length :=
  ⟨rfl, rfl, rfl, collectFrom_length m.extracted⟩

theorem production_io_failure {entry : Entry} {s : Supplied entry}
    (original : IO.Error) (failed : s.returned = .ioFailure original)
    {world finalWorld : Void IO.RealWorld}
    (produced : Production s world finalWorld s.evidence) :
    call s.designation world = .error original finalWorld ∧
      s.evidence = .ioFailure original := by
  constructor
  · simpa only [failed, Returned.toOut] using produced.1
  · simp only [Supplied.evidence, failed, project]

theorem production_application_failure {entry : Entry} {s : Supplied entry}
    (original : ModernClassifierCifarExperiment.Failure)
    (failed : s.returned = .application (.error original))
    {world finalWorld : Void IO.RealWorld}
    (produced : Production s world finalWorld s.evidence) :
    call s.designation world = .ok (.error original) finalWorld ∧
      s.evidence = .application (.error original) := by
  constructor
  · simpa only [failed, Returned.toOut] using produced.1
  · simp only [Supplied.evidence, failed, project, extractOutcome]

/-- The caller chooses whether shared initial generator states are required.
Separate states imply neither unequal outputs nor statistical independence. -/
inductive GeneratorPolicy where
  | sameInitialStates
  | separatelyDesignated
  deriving DecidableEq, Repr

def GeneratorsCompatible (policy : GeneratorPolicy) (left right : Generators) : Prop :=
  match policy with
  | .sameInitialStates => left = right
  | .separatelyDesignated => True

/-- Shared facts for this selected all-completed-pass comparison. Different
method coefficients and, under the separate policy, generator states remain
explicit in the two designations. Pass indices are not required to match. -/
def Compatible (policy : GeneratorPolicy) (baseline : Designation .adam)
    (candidate : Designation .adamW) : Prop :=
  baseline.program = candidate.program ∧
  baseline.environment = candidate.environment ∧
  baseline.input = candidate.input ∧
  baseline.configuration = candidate.configuration ∧
  baseline.protocol = candidate.protocol ∧
  Supported baseline ∧ Supported candidate ∧
  GeneratorsCompatible policy baseline.generators candidate.generators ∧
  baseline.instanceId ≠ candidate.instanceId

structure Paired {baseline : Designation .adam} {candidate : Designation .adamW}
    (b : Imported baseline) (c : Imported candidate) (policy : GeneratorPolicy) where
  compatible : Compatible policy b.source.designation c.source.designation
  baselineMeasurement : Measured b.source
  candidateMeasurement : Measured c.source

inductive PairFailure where
  | incompatible
  | baselineMeasurement
  | candidateMeasurement
  deriving DecidableEq, Repr

/-- Both original imported sources remain arguments of the returned dependent
type. On failure the caller retains them, including the full evidence payload. -/
noncomputable def consumePair {baseline : Designation .adam} {candidate : Designation .adamW}
    (b : Imported baseline) (c : Imported candidate) (policy : GeneratorPolicy) :
    Except PairFailure (Paired b c policy) := by
  classical
  exact if h : Compatible policy b.source.designation c.source.designation then
    match measure b.source with
    | .error _ => .error .baselineMeasurement
    | .ok bm => match measure c.source with
      | .error _ => .error .candidateMeasurement
      | .ok cm => .ok ⟨h, bm, cm⟩
  else .error .incompatible

theorem consumePair_rejects_incompatible
    {baseline : Designation .adam} {candidate : Designation .adamW}
    (b : Imported baseline) (c : Imported candidate) (policy : GeneratorPolicy)
    (different : ¬ Compatible policy b.source.designation c.source.designation) :
    consumePair b c policy = .error .incompatible := by
  classical
  simp only [consumePair, dif_neg different]

def Paired.query {baseline : Designation .adam} {candidate : Designation .adamW}
    {b : Imported baseline} {c : Imported candidate} {policy : GeneratorPolicy}
    (paired : Paired b c policy) : ComparisonQuery :=
  comparison paired.baselineMeasurement.values paired.candidateMeasurement.values

/-- Full-horizon eligibility is separate from all-completed-pass consumption.
Both the stop tag and the actual number of completed records must agree. -/
def CompleteHorizon {State : Type} {n : Nat} (passes : Nat) (run : RunResult State n) : Prop :=
  run.stopped = none ∧ run.completed.length = passes

theorem stopped_not_complete {State : Type} {n passes : Nat}
    (run : RunResult State n) (stop : Stop) (stopped : run.stopped = some stop) :
    ¬ CompleteHorizon passes run := by
  intro h
  have empty := h.1
  rw [stopped] at empty
  cases empty

/-- The same dataset-derived evaluation set, indexed by its sample stream. -/
private def streamEvaluationSet (data : ModernClassifierLabelledData.Dataset)
    (nonempty : 0 < data.size) (unique : ModernClassifierLabelledData.UniqueIds data) :
    AdamW.EvaluationSet (ModernClassifierLabelledData.stream data).size 10 :=
  ModernClassifierLabelledData.evaluationSet data nonempty unique

/-- This proposition exposes the actual evaluation operation, not just a
description string or an assumed numerical error. -/
def TestMeaning (d : ModernShakeClassifier.ClassifierConfig) (protocol : Protocol)
    (raw : RawInput)
    (StateFamily : (α : Type) → [TorchLean.Storage α] → Spec.Shape → Type)
    (value : Rat) : Prop :=
  ∃ (data : ModernClassifierLabelledData.Dataset × ModernClassifierLabelledData.Dataset)
    (decoded : ModernClassifierCifarInput.decodeSix raw = .ok data)
    (augmentation : ModernClassifierRandomness.SeedCounter)
    (checkpoint : ModernClassifierTrainingSequence.TrainingState d StateFamily),
    let validation := (ModernClassifierPreprocessing.validationDataset data.2 augmentation).1
    let samples := ModernClassifierLabelledData.stream validation
    let evaluation := streamEvaluationSet validation
      (Nat.lt_of_lt_of_eq (k := validation.size)
        (ModernClassifierCifarExperiment.test_nonempty decoded)
        (ModernClassifierPreprocessing.validationDataset_size data.2 augmentation).symm)
      (ModernClassifierPreprocessing.validationDataset_unique data.2 augmentation
        (ModernClassifierCifarInput.decodeSix_unique decoded).2)
    ∃ result : ModernTop1.Evaluation samples.size,
      ModernClassifierMeasurement.checkpointEvaluation protocol.testName protocol.testBatchSize
        samples evaluation d checkpoint.size checkpoint.positive checkpoint.tensors = .ok result ∧
      value = ModernTop1.errorFraction result

theorem adam_measurement {s : Supplied .adam} (m : Measured s)
    {world finalWorld : Void IO.RealWorld}
    (produced : Production s world finalWorld s.evidence)
    (i : Index (series m.values)) :
    (∃ batches,
      (recordAt m.result.run m.values m.extracted i).trajectory =
        .ok (batches, (valueAt m.values i).1) ∧
      (recordAt m.result.run m.values m.extracted i).test = .ok (valueAt m.values i).2 ∧
      LossMeaning (recordAt m.result.run m.values m.extracted i).records batches
        (valueAt m.values i).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    TestMeaning s.designation.configuration s.designation.protocol s.designation.input
      (AdamFamily Binary32) (valueAt m.values i).2 := by
  let d := s.designation
  have returned := m.return_equation produced
  constructor
  · exact adam_value_meaning d.configuration d.setting.1 d.setting.2 d.protocol d.input
      d.generators.augmentation d.generators.shuffle d.generators.shake
      world finalWorld m.result m.values returned m.extracted i
  · obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
      success, order, length, bound, complete, curve, stopped⟩ :=
      adam_extracted d.configuration d.setting.1 d.setting.2 d.protocol d.input
        d.generators.augmentation d.generators.shuffle d.generators.shake
        world finalWorld m.result m.values returned m.extracted
    obtain ⟨pass, before, after, start, finish, batches, step, test, measured, rest⟩ := curve i
    exact ⟨data, decoded, after.2.augmentation, after.1,
      testAt_fraction d.protocol data.2 (ModernClassifierCifarExperiment.test_nonempty decoded)
        (ModernClassifierCifarInput.decodeSix_unique decoded).2 after.2.augmentation after.1
        (valueAt m.values i).2 measured⟩

theorem adamW_measurement {s : Supplied .adamW} (m : Measured s)
    {world finalWorld : Void IO.RealWorld}
    (produced : Production s world finalWorld s.evidence)
    (i : Index (series m.values)) :
    (∃ batches,
      (recordAt m.result.run m.values m.extracted i).trajectory =
        .ok (batches, (valueAt m.values i).1) ∧
      (recordAt m.result.run m.values m.extracted i).test = .ok (valueAt m.values i).2 ∧
      LossMeaning (recordAt m.result.run m.values m.extracted i).records batches
        (valueAt m.values i).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    TestMeaning s.designation.configuration s.designation.protocol s.designation.input
      (AdamWFamily Binary32) (valueAt m.values i).2 := by
  let d := s.designation
  have returned := m.return_equation produced
  constructor
  · exact adamW_value_meaning d.configuration d.setting d.protocol d.input
      d.generators.augmentation d.generators.shuffle d.generators.shake
      world finalWorld m.result m.values returned m.extracted i
  · obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
      success, order, length, bound, complete, curve, stopped⟩ :=
      adamW_extracted d.configuration d.setting d.protocol d.input
        d.generators.augmentation d.generators.shuffle d.generators.shake
        world finalWorld m.result m.values returned m.extracted
    obtain ⟨pass, before, after, start, finish, batches, step, test, measured, rest⟩ := curve i
    exact ⟨data, decoded, after.2.augmentation, after.1,
      testAt_fraction d.protocol data.2 (ModernClassifierCifarExperiment.test_nonempty decoded)
        (ModernClassifierCifarInput.decodeSix_unique decoded).2 after.2.augmentation after.1
        (valueAt m.values i).2 measured⟩

/-- A comparison derived from successful designated production. No loss,
error, favorable difference, aggregation correctness or whole-program
equivalence is an empirical hypothesis. The values are the checked extraction
from each actual return. Both designations remain in the paired argument. -/
theorem paired_comparison {baseline : Designation .adam} {candidate : Designation .adamW}
    {b : Imported baseline} {c : Imported candidate} {policy : GeneratorPolicy}
    (paired : Paired b c policy) (worldB finalB worldC finalC : Void IO.RealWorld)
    (producedB : Production b.source worldB finalB b.source.evidence)
    (producedC : Production c.source worldC finalC c.source.evidence)
    (tolerance : Rat)
    (p : PairIndex (series paired.baselineMeasurement.values)
      (series paired.candidateMeasurement.values)) :
    let bm := paired.baselineMeasurement
    let cm := paired.candidateMeasurement
    (∃ batches, LossMeaning (recordAt bm.result.run bm.values bm.extracted p.1).records
      batches (valueAt bm.values p.1).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    (∃ batches, LossMeaning (recordAt cm.result.run cm.values cm.extracted p.2).records
      batches (valueAt cm.values p.2).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    TestMeaning b.source.designation.configuration b.source.designation.protocol
      b.source.designation.input (AdamFamily Binary32) (valueAt bm.values p.1).2 ∧
    TestMeaning c.source.designation.configuration c.source.designation.protocol
      c.source.designation.input (AdamWFamily Binary32) (valueAt cm.values p.2).2 ∧
    (p ∈ paired.query.actual (exactValues bm.values) (exactValues cm.values) tolerance ↔
      |(valueAt cm.values p.2).1 - (valueAt bm.values p.1).1| ≤ tolerance) ∧
    pairErrorLower (series bm.values) (series cm.values) p =
      (valueAt cm.values p.2).2 - (valueAt bm.values p.1).2 ∧
    pairErrorUpper (series bm.values) (series cm.values) p =
      (valueAt cm.values p.2).2 - (valueAt bm.values p.1).2 := by
  obtain ⟨⟨bb, bt, be, bl, bn⟩, btest⟩ :=
    adam_measurement paired.baselineMeasurement producedB p.1
  obtain ⟨⟨cb, ct, ce, cl, cn⟩, ctest⟩ :=
    adamW_measurement paired.candidateMeasurement producedC p.2
  exact ⟨⟨bb, bl, bn⟩, ⟨cb, cl, cn⟩, btest, ctest,
    comparison_actual_iff _ _ tolerance p, comparison_error _ _ p⟩

end ModernClassifierExecutionEvidence
