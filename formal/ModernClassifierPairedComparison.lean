import ModernClassifierCifarExperiment
import AdamW.ReportedPaired
import Mathlib.Data.List.Forall2

/-!
Ordered loss/error pairs projected from the same completed modern pass.
Extraction preserves the source run and its stopped status. A missing channel
rejects the first affected position and retains both original channel outcomes
and the successful prefix. Singleton intervals carry no paper source location.
The comparisons use every supplied rational tolerance without interpreting it
as historical similarity, statistical evidence, or an advantage of one method.
-/

namespace ModernClassifierPairedComparison

open Spec TorchLean
open ModernClassifierScheduledExperiment
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingSequence (StepRecord)
open ModernClassifierTrajectoryLoss (trajectoryLoss LossMeaning)
open ModernClassifierLabelledData (Dataset UniqueIds stream evaluationSet)
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierCifarInput (RawInput decodeSix decodeSix_unique)
open ModernClassifierCifarExperiment (Result DecodedContents test_nonempty)
open ModernClassifierTrainedMeasurement (adamStart adamWStart)
open AdamW.ReportedPaired
open AdamW.Execution (Reading)

/-- Loss first, then the test-error fraction from the same pass record. -/
abbrev Values := Rat × Rat

def paired {n : Nat} (record : PassRecord n) : Option Values :=
  match record.trajectory, record.test with
  | .ok measured, .ok error => some (measured.2, error)
  | _, _ => none

/-- The original record retains both channel results, even when both failed. -/
structure ExtractionFailure (n : Nat) where
  position : Nat
  record : PassRecord n
  «prefix» : List Values

def collectFrom {n : Nat} (offset : Nat) :
    List (PassRecord n) → Except (ExtractionFailure n) (List Values)
  | [] => .ok []
  | record :: records =>
      match paired record with
      | none => .error ⟨offset, record, []⟩
      | some value =>
          match collectFrom (offset + 1) records with
          | .ok rest => .ok (value :: rest)
          | .error failure => .error { failure with «prefix» := value :: failure.«prefix» }

structure Extraction (State : Type) (n : Nat) where
  source : RunResult State n
  outcome : Except (ExtractionFailure n) (List Values)

def extract {State : Type} {n : Nat} (source : RunResult State n) : Extraction State n :=
  ⟨source, collectFrom 0 source.completed⟩

def extractEntry {State : Type} (result : ModernClassifierCifarExperiment.Result State) :
    Extraction State result.testSize := extract result.run

/-- Project a returned value, not another IO action. Outer decoder/configuration
failures remain outer failures with their exact existing payload. -/
def extractOutcome {State : Type} :
    Except ModernClassifierCifarExperiment.Failure (Result State) →
      Except ModernClassifierCifarExperiment.Failure (Sigma (Extraction State))
  | .error failure => .error failure
  | .ok result => .ok ⟨result.testSize, extractEntry result⟩

theorem extractOutcome_error {State : Type} (failure : ModernClassifierCifarExperiment.Failure) :
    extractOutcome (State := State) (.error failure) = .error failure := rfl

theorem extractOutcome_ok {State : Type} (result : Result State) :
    extractOutcome (.ok result) = .ok ⟨result.testSize, extractEntry result⟩ := rfl

theorem paired_some_iff {n : Nat} (record : PassRecord n) (value : Values) :
    paired record = some value ↔ ∃ batches,
      record.trajectory = .ok (batches, value.1) ∧ record.test = .ok value.2 := by
  rcases value with ⟨loss, error⟩
  cases ht : record.test with
  | error failure => cases hl : record.trajectory <;> simp [paired, ht, hl]
  | ok test =>
      cases hl : record.trajectory with
      | error failure => simp [paired, ht, hl]
      | ok measured =>
          rcases measured with ⟨batches, mean⟩
          simp [paired, ht, hl, Prod.mk.injEq]

theorem paired_none_iff {n : Nat} (record : PassRecord n) :
    paired record = none ↔
      (∃ error, record.test = .error error) ∨
      (∃ error, record.trajectory = .error error) := by
  cases ht : record.test <;> cases hl : record.trajectory <;> simp [paired, ht, hl]

theorem collectFrom_ok_iff {n : Nat} (offset : Nat) (records : List (PassRecord n))
    (values : List Values) :
    collectFrom offset records = .ok values ↔
      List.Forall₂ (fun record value => paired record = some value) records values := by
  constructor
  · intro returned
    induction records generalizing offset values with
    | nil =>
        have same : values = [] := by simpa only [collectFrom, Except.ok.injEq] using returned.symm
        subst values
        exact .nil
    | cons record records ih =>
        cases head : paired record with
        | none => simp [collectFrom, head] at returned
        | some value =>
            cases tail : collectFrom (offset + 1) records with
            | error failure => simp [collectFrom, head, tail] at returned
            | ok rest =>
                have same : values = value :: rest := by
                  simpa only [collectFrom, head, tail, Except.ok.injEq] using returned.symm
                subst values
                exact .cons head (ih (offset + 1) rest tail)
  · intro related
    induction related generalizing offset with
    | nil => rfl
    | cons head tail ih => simp only [collectFrom, head, ih (offset + 1)]

theorem collectFrom_length {n : Nat} {offset : Nat} {records : List (PassRecord n)}
    {values : List Values} (returned : collectFrom offset records = .ok values) :
    values.length = records.length :=
  ((collectFrom_ok_iff offset records values).1 returned).length_eq.symm

theorem collectFrom_position {n : Nat} {offset : Nat} {records : List (PassRecord n)}
    {values : List Values} (returned : collectFrom offset records = .ok values)
    (i : Nat) (hr : i < records.length) (hv : i < values.length) :
    ∃ batches, (records.get ⟨i, hr⟩).trajectory = .ok (batches, (values.get ⟨i, hv⟩).1) ∧
      (records.get ⟨i, hr⟩).test = .ok (values.get ⟨i, hv⟩).2 :=
  (paired_some_iff _ _).1 (((collectFrom_ok_iff offset records values).1 returned).get hr hv)

/-- No earlier record failed: the retained prefix is the complete successful
projection of exactly the preceding original records. -/
theorem collectFrom_failure {n : Nat} (offset : Nat) (records : List (PassRecord n))
    (failure : ExtractionFailure n) (failed : collectFrom offset records = .error failure) :
    ∃ before suffix,
      records = before ++ failure.record :: suffix ∧
      collectFrom offset before = .ok failure.«prefix» ∧
      failure.position = offset + before.length ∧ paired failure.record = none := by
  induction records generalizing offset failure with
  | nil => simp [collectFrom] at failed
  | cons record records ih =>
      cases head : paired record with
      | none =>
          have same : ExtractionFailure.mk offset record [] = failure := by
            simpa only [collectFrom, head, Except.error.injEq] using failed
          subst failure
          exact ⟨[], records, rfl, rfl, by simp, head⟩
      | some value =>
          cases tail : collectFrom (offset + 1) records with
          | ok rest => simp [collectFrom, head, tail] at failed
          | error rejected =>
              have same : { rejected with «prefix» := value :: rejected.«prefix» } = failure := by
                simpa only [collectFrom, head, tail, Except.error.injEq] using failed
              subst failure
              obtain ⟨before, suffix, shape, accepted, position, bad⟩ :=
                ih (offset + 1) rejected tail
              refine ⟨record :: before, suffix, ?_, ?_, ?_, bad⟩
              · simp only [List.cons_append, shape]
              · simp only [collectFrom, head, accepted]
              · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  using position

theorem collectFrom_of_failure {n : Nat} {before : List (PassRecord n)}
    {«prefix» : List Values}
    (accepted : List.Forall₂ (fun record value => paired record = some value) before «prefix»)
    (record : PassRecord n) (bad : paired record = none) (suffix : List (PassRecord n))
    (offset : Nat) :
    collectFrom offset (before ++ record :: suffix) =
      .error ⟨offset + before.length, record, «prefix»⟩ := by
  induction accepted generalizing offset with
  | nil => simp [collectFrom, bad]
  | cons head tail ih =>
      simp [collectFrom, head, ih (offset + 1), Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

theorem collectFrom_error_iff {n : Nat} (offset : Nat) (records : List (PassRecord n))
    (failure : ExtractionFailure n) :
    collectFrom offset records = .error failure ↔
      ∃ before suffix,
        records = before ++ failure.record :: suffix ∧
        collectFrom offset before = .ok failure.«prefix» ∧
        failure.position = offset + before.length ∧ paired failure.record = none := by
  constructor
  · exact collectFrom_failure offset records failure
  · rintro ⟨before, suffix, shape, accepted, position, bad⟩
    have generated := collectFrom_of_failure
      ((collectFrom_ok_iff offset before failure.«prefix»).1 accepted)
      failure.record bad suffix offset
    simpa only [← shape, ← position] using generated

theorem extract_preserves {State : Type} {n : Nat} (run : RunResult State n) :
    (extract run).source = run ∧
      (extract run).source.stopped = run.stopped ∧
      (extract run).source.lastComplete = run.lastComplete := ⟨rfl, rfl, rfl⟩

theorem extract_failure {State : Type} {n : Nat} (run : RunResult State n)
    (failure : ExtractionFailure n) (failed : (extract run).outcome = .error failure) :
    ∃ before suffix,
      run.completed = before ++ failure.record :: suffix ∧
      collectFrom 0 before = .ok failure.«prefix» ∧
      failure.position = before.length ∧ paired failure.record = none := by
  simpa only [Nat.zero_add] using collectFrom_failure 0 run.completed failure failed

theorem extract_failure_position {State : Type} {n : Nat} (run : RunResult State n)
    (failure : ExtractionFailure n) (failed : (extract run).outcome = .error failure) :
    failure.position = failure.«prefix».length ∧ failure.position < run.completed.length := by
  obtain ⟨before, suffix, shape, accepted, position, _⟩ := extract_failure run failure failed
  have length := collectFrom_length accepted
  constructor
  · exact position.trans length.symm
  · rw [shape, List.length_append, List.length_cons, position]
    omega

/-- Descriptions do not substitute for the return/projection theorems below. -/
def metadata : QuantityMetadata where
  lossSemantics := some "Example-weighted decoded-binary32 batch objectives along one completed pass"
  lossMetric := some "Trajectory training loss"
  lossUnit := none
  errorMetric := .top1
  errorUnit := .fraction
  aggregation := some "One pair per returned completed pass, in source-list order"
  selection := some "All completed passes; reject the first missing measurement"

/-- The existing interval constructor is used as an exact singleton, not as
an assertion that a figure was read. -/
def singleton (value : Rat) : Reading :=
  .figure value value (le_refl value) "Exact projection of a modern returned pass; not a paper reading"

def pairReading (value : Values) : PairReading :=
  ⟨singleton value.1, singleton value.2, none⟩

def series (values : List Values) : Series :=
  ⟨metadata, values.map pairReading⟩

def valueAt (values : List Values) (i : Index (series values)) : Values :=
  values.get ⟨i.val, by simpa only [series, List.length_map] using i.isLt⟩

theorem series_reading (values : List Values) (i : Index (series values)) :
    (series values).reading i = pairReading (valueAt values i) := by
  exact List.getElem_map pairReading (l := values) (i := i.val) (h := i.isLt)

def exactValues (values : List Values) : ExactValues (series values) where
  loss := fun i => (valueAt values i).1
  error := fun i => (valueAt values i).2
  admitted := by
    intro i
    simp only [series_reading]
    exact ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

def comparison (baseline candidate : List Values) : ComparisonQuery :=
  ⟨series baseline, series candidate, rfl, rfl⟩

def sourceIndex {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values)
    (i : Index (series values)) : Fin run.completed.length :=
  ⟨i.val, by
    have bound : i.val < values.length := by
      simpa only [series, List.length_map] using i.isLt
    exact Nat.lt_of_lt_of_eq bound (collectFrom_length success)⟩

def recordAt {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values)
    (i : Index (series values)) : PassRecord n :=
  run.completed.get (sourceIndex run values success i)

theorem sourceIndex_val {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values)
    (i : Index (series values)) : (sourceIndex run values success i).val = i.val := rfl

theorem series_length {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values) :
    (series values).readings.length = run.completed.length := by
  simpa only [series, List.length_map] using collectFrom_length success

theorem series_metadata (values : List Values) :
    (series values).metadata.errorMetric = .top1 ∧
      (series values).metadata.errorUnit = .fraction := ⟨rfl, rfl⟩

theorem series_no_paper_source (values : List Values) (i : Index (series values)) :
    ((series values).reading i).source = none := by
  rw [series_reading] <;> rfl

theorem recordAt_pair {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values)
    (i : Index (series values)) :
    ∃ batches, (recordAt run values success i).trajectory =
        .ok (batches, (valueAt values i).1) ∧
      (recordAt run values success i).test = .ok (valueAt values i).2 :=
  collectFrom_position success i.val (sourceIndex run values success i).isLt
    (by simpa only [series, List.length_map] using i.isLt)

theorem recordAt_mem {State : Type} {n : Nat} (run : RunResult State n)
    (values : List Values) (success : (extract run).outcome = .ok values)
    (i : Index (series values)) : recordAt run values success i ∈ run.completed :=
  List.get_mem _ _

theorem singleton_admits (value other : Rat) :
    (singleton value).Admits other ↔ other = value := by
  change (value ≤ other ∧ other ≤ value) ↔ other = value
  constructor
  · exact fun h => le_antisymm h.2 h.1
  · rintro rfl
    exact ⟨le_rfl, le_rfl⟩

theorem exactValues_forced (values : List Values) (other : ExactValues (series values))
    (i : Index (series values)) :
    other.loss i = (valueAt values i).1 ∧ other.error i = (valueAt values i).2 := by
  have admitted := other.admitted i
  simp only [series_reading] at admitted
  exact ⟨(singleton_admits _ _).1 admitted.1, (singleton_admits _ _).1 admitted.2⟩

theorem singleton_min (baseline candidate : Rat) :
    minAbsDifference (singleton baseline) (singleton candidate) = |candidate - baseline| := by
  obtain ⟨x, y, hx, hy, equal⟩ :=
    minAbsDifference_attained (singleton baseline) (singleton candidate)
  rcases (singleton_admits baseline x).1 hx with rfl
  rcases (singleton_admits candidate y).1 hy with rfl
  exact equal

theorem singleton_max (baseline candidate : Rat) :
    maxAbsDifference (singleton baseline) (singleton candidate) = |candidate - baseline| := by
  obtain ⟨x, y, hx, hy, equal⟩ :=
    maxAbsDifference_attained (singleton baseline) (singleton candidate)
  rcases (singleton_admits baseline x).1 hx with rfl
  rcases (singleton_admits candidate y).1 hy with rfl
  exact equal

theorem comparison_actual_iff (baseline candidate : List Values) (tolerance : Rat)
    (p : PairIndex (series baseline) (series candidate)) :
    p ∈ (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
        tolerance ↔ |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance :=
  mem_actualMatched_iff _ _ _ _ _ _

theorem comparison_possible_iff (baseline candidate : List Values) (tolerance : Rat)
    (p : PairIndex (series baseline) (series candidate)) :
    p ∈ (comparison baseline candidate).possible tolerance ↔
      |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance := by
  change p ∈ possiblyMatched (series baseline) (series candidate) tolerance ↔ _
  rw [mem_possiblyMatched_iff]
  simp only [pairMinLoss, series_reading, pairReading, singleton_min]

theorem comparison_robust_iff (baseline candidate : List Values) (tolerance : Rat)
    (p : PairIndex (series baseline) (series candidate)) :
    p ∈ (comparison baseline candidate).robust tolerance ↔
      |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance := by
  change p ∈ robustlyMatched (series baseline) (series candidate) tolerance ↔ _
  rw [mem_robustlyMatched_iff]
  simp only [pairMaxLoss, series_reading, pairReading, singleton_max]

theorem comparison_error (baseline candidate : List Values)
    (p : PairIndex (series baseline) (series candidate)) :
    pairErrorLower (series baseline) (series candidate) p =
        (valueAt candidate p.2).2 - (valueAt baseline p.1).2 ∧
      pairErrorUpper (series baseline) (series candidate) p =
        (valueAt candidate p.2).2 - (valueAt baseline p.1).2 := by
  simp only [pairErrorLower, pairErrorUpper, series_reading, pairReading,
    errorDifferenceLower, errorDifferenceUpper, singleton, Reading.lower, Reading.upper,
    and_self]

theorem comparison_matches (baseline candidate : List Values) (tolerance : Rat) :
    (comparison baseline candidate).robust tolerance =
        (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
          tolerance ∧
      (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
          tolerance = (comparison baseline candidate).possible tolerance := by
  constructor
  · apply Finset.ext
    intro p
    exact (comparison_robust_iff baseline candidate tolerance p).trans
      (comparison_actual_iff baseline candidate tolerance p).symm
  · apply Finset.ext
    intro p
    exact (comparison_actual_iff baseline candidate tolerance p).trans
      (comparison_possible_iff baseline candidate tolerance p).symm

theorem comparison_nonempty_iff (baseline candidate : List Values) (tolerance : Rat) :
    ((comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
      tolerance).Nonempty ↔
      ∃ p : PairIndex (series baseline) (series candidate),
        |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance := by
  constructor
  · rintro ⟨p, member⟩
    exact ⟨p, (comparison_actual_iff baseline candidate tolerance p).1 member⟩
  · rintro ⟨p, within⟩
    exact ⟨p, (comparison_actual_iff baseline candidate tolerance p).2 within⟩

theorem comparison_empty_left (candidate : List Values) (tolerance : Rat) :
    (comparison [] candidate).actual (exactValues []) (exactValues candidate) tolerance = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p
  exact Fin.elim0 p.1

theorem comparison_empty_right (baseline : List Values) (tolerance : Rat) :
    (comparison baseline []).actual (exactValues baseline) (exactValues []) tolerance = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p
  exact Fin.elim0 p.2

private theorem cast_measurement_eq_ok {n m : Nat} (sameSize : n = m)
    (outcome : Except (ModernClassifierMeasurement.MeasurementFailure n) Rat) (value : Rat)
    (returned : cast (congrArg
      (fun size => Except (ModernClassifierMeasurement.MeasurementFailure size) Rat)
      sameSize) outcome = .ok value) :
    outcome = .ok value := by
  cases sameSize
  exact returned

private theorem mapped_measurement_eq_ok {α β ε : Type}
    (f : α → β) (outcome : Except ε α) (value : β)
    (returned : outcome.map f = .ok value) :
    ∃ result, outcome = .ok result ∧ value = f result := by
  cases outcome with
  | error failure => cases returned
  | ok result => exact ⟨result, rfl, (Except.ok.inj returned).symm⟩

/-- The same dataset-derived evaluation set, indexed by its sample stream. -/
private def streamEvaluationSet (data : Dataset) (nonempty : 0 < data.size)
    (unique : UniqueIds data) : AdamW.EvaluationSet (stream data).size 10 :=
  evaluationSet data nonempty unique

private theorem labelled_testError_fraction {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (protocol : Protocol) (data : Dataset) (nonempty : 0 < data.size) (unique : UniqueIds data)
    (checkpoint : ModernClassifierTrainingSequence.TrainingState cfg State) (value : Rat)
    (returned : ModernClassifierLabelledData.testError data nonempty unique
      protocol.testName protocol.testBatchSize cfg checkpoint.size checkpoint.positive
      checkpoint.tensors = .ok value) :
    ∃ result : ModernTop1.Evaluation (stream data).size,
      ModernClassifierMeasurement.checkpointEvaluation protocol.testName protocol.testBatchSize
        (stream data) (streamEvaluationSet data nonempty unique) cfg
        checkpoint.size checkpoint.positive checkpoint.tensors = .ok result ∧
      value = ModernTop1.errorFraction result :=
  mapped_measurement_eq_ok ModernTop1.errorFraction
    (ModernClassifierMeasurement.checkpointEvaluation protocol.testName protocol.testBatchSize
      (stream data) (streamEvaluationSet data nonempty unique) cfg
      checkpoint.size checkpoint.positive checkpoint.tensors) value returned

/-- The test equation consumed below is the actual complete checkpoint
evaluation's exact Top-1 error fraction, without supplying predictions. -/
theorem testAt_fraction {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (protocol : Protocol) (test : Dataset) (nonempty : 0 < test.size) (unique : UniqueIds test)
    (augmentation : SeedCounter)
    (checkpoint : ModernClassifierTrainingSequence.TrainingState cfg State) (value : Rat)
    (returned : testAt protocol test nonempty unique augmentation checkpoint = .ok value) :
    let validation := (ModernClassifierPreprocessing.validationDataset test augmentation).1
    let samples := stream validation
    let evaluation : AdamW.EvaluationSet samples.size 10 :=
      streamEvaluationSet validation
        (Nat.lt_of_lt_of_eq (k := validation.size) nonempty
          (ModernClassifierPreprocessing.validationDataset_size test augmentation).symm)
        (ModernClassifierPreprocessing.validationDataset_unique test augmentation unique)
    ∃ result : ModernTop1.Evaluation samples.size,
      ModernClassifierMeasurement.checkpointEvaluation protocol.testName protocol.testBatchSize
        samples evaluation cfg checkpoint.size checkpoint.positive checkpoint.tensors = .ok result ∧
      value = ModernTop1.errorFraction result := by
  let validation := (ModernClassifierPreprocessing.validationDataset test augmentation).1
  have sameSize : validation.size = test.size :=
    ModernClassifierPreprocessing.validationDataset_size test augmentation
  have positive : 0 < validation.size :=
    Nat.lt_of_lt_of_eq (k := validation.size) nonempty sameSize.symm
  have identities : UniqueIds validation :=
    ModernClassifierPreprocessing.validationDataset_unique test augmentation unique
  have measured : ModernClassifierLabelledData.testError validation positive identities
      protocol.testName protocol.testBatchSize cfg checkpoint.size checkpoint.positive
      checkpoint.tensors = .ok value := by
    apply cast_measurement_eq_ok sameSize
    exact returned
  exact labelled_testError_fraction protocol validation positive identities checkpoint value measured

/-! Whole byte-entry returns, with all three initial generators and both IO
worlds explicit. Successful extraction is not successful horizon completion. -/

theorem adam_extracted (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adam cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2
        ⟨augmentation, shuffle, shake⟩ world = .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamPass cfg lam setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamStart protocol.trainBatchSize valid.2.2.1 cfg setting,
            ⟨augmentation, shuffle, shake⟩) world actual finalWorld ∧
        ∃ success : (extract actual).outcome = .ok values,
          actual.completed.map PassRecord.pass = List.range' 0 actual.completed.length ∧
          values.length = actual.completed.length ∧ values.length ≤ protocol.passes ∧
          (actual.stopped = none → values.length = protocol.passes) ∧
          (∀ i : Index (series values), ∃ pass before after start finish batches,
            PassSuccess (adamStep cfg lam (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              pass before start (recordAt actual values success i) after finish ∧
            (recordAt actual values success i).test = .ok (valueAt values i).2 ∧
            testAt protocol data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              after.2.augmentation after.1 = .ok (valueAt values i).2 ∧
            (recordAt actual values success i).trajectory = .ok (batches, (valueAt values i).1) ∧
            trajectoryLoss (recordAt actual values success i).records =
              .ok (batches, (valueAt values i).1) ∧
            LossMeaning (recordAt actual values success i).records batches (valueAt values i).1 ∧
            AdamW.MatchedLoss.totalExamples batches = 50000) ∧
          (∀ stop : Stop, actual.stopped = some stop →
            ∃ entryWorld, PassStopped
              (adamStep cfg lam (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 stop.pass actual.lastComplete entryWorld stop.failure finalWorld) := by
  obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
    order, bound, curve, stopped⟩ :=
    ModernClassifierCifarExperiment.adam_return cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  have length := collectFrom_length extracted
  refine ⟨data, decoded, actual, contents, rfl, called, valid, base, trace, extracted,
    order, length, length.le.trans bound, ?_, ?_, stopped⟩
  · intro complete
    exact length.trans (trace.complete_length complete)
  · intro i
    obtain ⟨pass, before, after, start, finish, actualPass, test, loss, size⟩ :=
      curve (recordAt actual values extracted i) (recordAt_mem actual values extracted i)
    obtain ⟨batches, measuredLoss, measuredTest⟩ := recordAt_pair actual values extracted i
    have lossReturn := loss.symm.trans measuredLoss
    have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning lossReturn
    exact ⟨pass, before, after, start, finish, batches, actualPass, measuredTest,
      test.symm.trans measuredTest, measuredLoss, lossReturn, meaning,
      meaning.denominator.trans size⟩

theorem adamW_extracted (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adamW cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2
        ⟨augmentation, shuffle, shake⟩ world = .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamWPass cfg setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamWStart protocol.trainBatchSize valid.2.2.1 cfg setting,
            ⟨augmentation, shuffle, shake⟩) world actual finalWorld ∧
        ∃ success : (extract actual).outcome = .ok values,
          actual.completed.map PassRecord.pass = List.range' 0 actual.completed.length ∧
          values.length = actual.completed.length ∧ values.length ≤ protocol.passes ∧
          (actual.stopped = none → values.length = protocol.passes) ∧
          (∀ i : Index (series values), ∃ pass before after start finish batches,
            PassSuccess (adamWStep cfg (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              pass before start (recordAt actual values success i) after finish ∧
            (recordAt actual values success i).test = .ok (valueAt values i).2 ∧
            testAt protocol data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
              after.2.augmentation after.1 = .ok (valueAt values i).2 ∧
            (recordAt actual values success i).trajectory = .ok (batches, (valueAt values i).1) ∧
            trajectoryLoss (recordAt actual values success i).records =
              .ok (batches, (valueAt values i).1) ∧
            LossMeaning (recordAt actual values success i).records batches (valueAt values i).1 ∧
            AdamW.MatchedLoss.totalExamples batches = 50000) ∧
          (∀ stop : Stop, actual.stopped = some stop →
            ∃ entryWorld, PassStopped
              (adamWStep cfg (protocol.updates data.1.size) setting.learningRate)
              protocol data.1 stop.pass actual.lastComplete entryWorld stop.failure finalWorld) := by
  obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
    order, bound, curve, stopped⟩ :=
    ModernClassifierCifarExperiment.adamW_return cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  have length := collectFrom_length extracted
  refine ⟨data, decoded, actual, contents, rfl, called, valid, base, trace, extracted,
    order, length, length.le.trans bound, ?_, ?_, stopped⟩
  · intro complete
    exact length.trans (trace.complete_length complete)
  · intro i
    obtain ⟨pass, before, after, start, finish, actualPass, test, loss, size⟩ :=
      curve (recordAt actual values extracted i) (recordAt_mem actual values extracted i)
    obtain ⟨batches, measuredLoss, measuredTest⟩ := recordAt_pair actual values extracted i
    have lossReturn := loss.symm.trans measuredLoss
    have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning lossReturn
    exact ⟨pass, before, after, start, finish, batches, actualPass, measuredTest,
      test.symm.trans measuredTest, measuredLoss, lossReturn, meaning,
      meaning.denominator.trans size⟩

theorem adam_value_meaning (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adam cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) (i : Index (series values)) :
    ∃ batches,
      (recordAt result.run values extracted i).trajectory = .ok (batches, (valueAt values i).1) ∧
      (recordAt result.run values extracted i).test = .ok (valueAt values i).2 ∧
      LossMeaning (recordAt result.run values extracted i).records batches (valueAt values i).1 ∧
      AdamW.MatchedLoss.totalExamples batches = 50000 := by
  obtain ⟨data, decoded, actual, _, same, _, _, _, _, _, _, curve, _⟩ :=
    ModernClassifierCifarExperiment.adam_return cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  obtain ⟨_, _, _, _, _, _, _, loss, size⟩ :=
    curve (recordAt actual values extracted i) (recordAt_mem actual values extracted i)
  obtain ⟨batches, measuredLoss, measuredTest⟩ := recordAt_pair actual values extracted i
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning
    (loss.symm.trans measuredLoss)
  exact ⟨batches, measuredLoss, measuredTest, meaning, meaning.denominator.trans size⟩

theorem adamW_value_meaning (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32))) (values : List Values)
    (returned : ModernClassifierCifarExperiment.adamW cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (extracted : (extractEntry result).outcome = .ok values) (i : Index (series values)) :
    ∃ batches,
      (recordAt result.run values extracted i).trajectory = .ok (batches, (valueAt values i).1) ∧
      (recordAt result.run values extracted i).test = .ok (valueAt values i).2 ∧
      LossMeaning (recordAt result.run values extracted i).records batches (valueAt values i).1 ∧
      AdamW.MatchedLoss.totalExamples batches = 50000 := by
  obtain ⟨data, decoded, actual, _, same, _, _, _, _, _, _, curve, _⟩ :=
    ModernClassifierCifarExperiment.adamW_return cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  obtain ⟨_, _, _, _, _, _, _, loss, size⟩ :=
    curve (recordAt actual values extracted i) (recordAt_mem actual values extracted i)
  obtain ⟨batches, measuredLoss, measuredTest⟩ := recordAt_pair actual values extracted i
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning
    (loss.symm.trans measuredLoss)
  exact ⟨batches, measuredLoss, measuredTest, meaning, meaning.denominator.trans size⟩

/-- A measurement rejection is still a return of the actual byte entry.
Its unchanged failed record contains the two actual channel outcomes. -/
theorem adam_rejected (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamSetting Binary32) (lam : Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamFamily Binary32)))
    (failure : ExtractionFailure result.testSize)
    (returned : ModernClassifierCifarExperiment.adam cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (failed : (extractEntry result).outcome = .error failure) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adam cfg setting lam protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2
        ⟨augmentation, shuffle, shake⟩ world = .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamPass cfg lam setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamStart protocol.trainBatchSize valid.2.2.1 cfg setting,
            ⟨augmentation, shuffle, shake⟩) world actual finalWorld ∧
        ∃ rejected : ExtractionFailure data.2.size,
          HEq failure rejected ∧ (extract actual).outcome = .error rejected ∧
          ∃ before suffix,
            actual.completed = before ++ rejected.record :: suffix ∧
            collectFrom 0 before = .ok rejected.«prefix» ∧
            rejected.position = before.length ∧ paired rejected.record = none ∧
            ∃ pass initial after start finish,
              PassSuccess (adamStep cfg lam (protocol.updates data.1.size) setting.learningRate)
                protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
                pass initial start rejected.record after finish ∧
              rejected.record.test = testAt protocol data.2 (test_nonempty decoded)
                (decodeSix_unique decoded).2 after.2.augmentation after.1 ∧
              rejected.record.trajectory = trajectoryLoss rejected.record.records ∧
              (rejected.record.records.map StepRecord.size).sum = 50000 ∧
              (∀ batches mean, rejected.record.trajectory = .ok (batches, mean) →
                LossMeaning rejected.record.records batches mean ∧
                  AdamW.MatchedLoss.totalExamples batches = 50000) := by
  obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
    _, _, curve, _⟩ :=
    ModernClassifierCifarExperiment.adam_return cfg setting lam protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  obtain ⟨before, suffix, shape, accepted, position, bad⟩ := extract_failure actual failure failed
  have member : failure.record ∈ actual.completed := by rw [shape]; simp
  obtain ⟨pass, initial, after, start, finish, actualPass, test, loss, size⟩ :=
    curve failure.record member
  refine ⟨data, decoded, actual, contents, rfl, called, valid, base, trace,
    failure, HEq.rfl, failed, before, suffix, shape, accepted, position, bad,
    pass, initial, after, start, finish, actualPass, test, loss, size, ?_⟩
  intro batches mean measured
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning (loss.symm.trans measured)
  exact ⟨meaning, meaning.denominator.trans size⟩

theorem adamW_rejected (cfg : ModernShakeClassifier.ClassifierConfig)
    (setting : AdamWSetting Binary32) (protocol : Protocol) (raw : RawInput)
    (augmentation : SeedCounter) (shuffle : Nat) (shake : SeedCounter)
    (world finalWorld : Void IO.RealWorld)
    (result : Result (Carried cfg (AdamWFamily Binary32)))
    (failure : ExtractionFailure result.testSize)
    (returned : ModernClassifierCifarExperiment.adamW cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world = .ok (.ok result) finalWorld)
    (failed : (extractEntry result).outcome = .error failure) :
    ∃ (data : Dataset × Dataset) (decoded : decodeSix raw = .ok data)
      (actual : RunResult (Carried cfg (AdamWFamily Binary32)) data.2.size),
      DecodedContents raw data ∧ result = ⟨data.2.size, actual⟩ ∧
      ModernClassifierScheduledExperiment.adamW cfg setting protocol data.1 data.2
        (test_nonempty decoded) (decodeSix_unique decoded).2
        ⟨augmentation, shuffle, shake⟩ world = .ok (.ok actual) finalWorld ∧
      ∃ valid : protocol.Valid data.1.size,
        Scalar.nonnegative setting.learningRate = true ∧
        RunTrace (adamWPass cfg setting.learningRate protocol data.1 data.2
          (test_nonempty decoded) (decodeSix_unique decoded).2)
          0 protocol.passes (adamWStart protocol.trainBatchSize valid.2.2.1 cfg setting,
            ⟨augmentation, shuffle, shake⟩) world actual finalWorld ∧
        ∃ rejected : ExtractionFailure data.2.size,
          HEq failure rejected ∧ (extract actual).outcome = .error rejected ∧
          ∃ before suffix,
            actual.completed = before ++ rejected.record :: suffix ∧
            collectFrom 0 before = .ok rejected.«prefix» ∧
            rejected.position = before.length ∧ paired rejected.record = none ∧
            ∃ pass initial after start finish,
              PassSuccess (adamWStep cfg (protocol.updates data.1.size) setting.learningRate)
                protocol data.1 data.2 (test_nonempty decoded) (decodeSix_unique decoded).2
                pass initial start rejected.record after finish ∧
              rejected.record.test = testAt protocol data.2 (test_nonempty decoded)
                (decodeSix_unique decoded).2 after.2.augmentation after.1 ∧
              rejected.record.trajectory = trajectoryLoss rejected.record.records ∧
              (rejected.record.records.map StepRecord.size).sum = 50000 ∧
              (∀ batches mean, rejected.record.trajectory = .ok (batches, mean) →
                LossMeaning rejected.record.records batches mean ∧
                  AdamW.MatchedLoss.totalExamples batches = 50000) := by
  obtain ⟨data, decoded, actual, contents, same, called, valid, base, trace,
    _, _, curve, _⟩ :=
    ModernClassifierCifarExperiment.adamW_return cfg setting protocol raw
      ⟨augmentation, shuffle, shake⟩ world finalWorld result returned
  subst result
  obtain ⟨before, suffix, shape, accepted, position, bad⟩ := extract_failure actual failure failed
  have member : failure.record ∈ actual.completed := by rw [shape]; simp
  obtain ⟨pass, initial, after, start, finish, actualPass, test, loss, size⟩ :=
    curve failure.record member
  refine ⟨data, decoded, actual, contents, rfl, called, valid, base, trace,
    failure, HEq.rfl, failed, before, suffix, shape, accepted, position, bad,
    pass, initial, after, start, finish, actualPass, test, loss, size, ?_⟩
  intro batches mean measured
  have meaning := ModernClassifierTrajectoryLoss.trajectoryLoss_meaning (loss.symm.trans measured)
  exact ⟨meaning, meaning.denominator.trans size⟩

/-- Every tolerance is an input. Both methods' numbers come from their actual
returned records; all error signs are retained in the same indexed comparison. -/
theorem adam_adamW_comparison
    (cfgB cfgC : ModernShakeClassifier.ClassifierConfig)
    (settingB : AdamSetting Binary32) (settingC : AdamWSetting Binary32) (lam : Binary32)
    (protocolB protocolC : Protocol) (rawB rawC : RawInput)
    (augmentationB augmentationC : SeedCounter) (shuffleB shuffleC : Nat)
    (shakeB shakeC : SeedCounter) (worldB finalB worldC finalC : Void IO.RealWorld)
    (resultB : Result (Carried cfgB (AdamFamily Binary32)))
    (resultC : Result (Carried cfgC (AdamWFamily Binary32)))
    (baseline candidate : List Values)
    (returnedB : ModernClassifierCifarExperiment.adam cfgB settingB lam protocolB rawB
      ⟨augmentationB, shuffleB, shakeB⟩ worldB = .ok (.ok resultB) finalB)
    (returnedC : ModernClassifierCifarExperiment.adamW cfgC settingC protocolC rawC
      ⟨augmentationC, shuffleC, shakeC⟩ worldC = .ok (.ok resultC) finalC)
    (extractedB : (extractEntry resultB).outcome = .ok baseline)
    (extractedC : (extractEntry resultC).outcome = .ok candidate)
    (tolerance : Rat) (p : PairIndex (series baseline) (series candidate)) :
    (∃ batches,
      (recordAt resultB.run baseline extractedB p.1).trajectory =
        .ok (batches, (valueAt baseline p.1).1) ∧
      (recordAt resultB.run baseline extractedB p.1).test = .ok (valueAt baseline p.1).2 ∧
      LossMeaning (recordAt resultB.run baseline extractedB p.1).records batches
        (valueAt baseline p.1).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    (∃ batches,
      (recordAt resultC.run candidate extractedC p.2).trajectory =
        .ok (batches, (valueAt candidate p.2).1) ∧
      (recordAt resultC.run candidate extractedC p.2).test = .ok (valueAt candidate p.2).2 ∧
      LossMeaning (recordAt resultC.run candidate extractedC p.2).records batches
        (valueAt candidate p.2).1 ∧ AdamW.MatchedLoss.totalExamples batches = 50000) ∧
    (p ∈ (comparison baseline candidate).actual (exactValues baseline) (exactValues candidate)
      tolerance ↔ |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance) ∧
    (p ∈ (comparison baseline candidate).possible tolerance ↔
      |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance) ∧
    (p ∈ (comparison baseline candidate).robust tolerance ↔
      |(valueAt candidate p.2).1 - (valueAt baseline p.1).1| ≤ tolerance) ∧
    pairErrorLower (series baseline) (series candidate) p =
        (valueAt candidate p.2).2 - (valueAt baseline p.1).2 ∧
    pairErrorUpper (series baseline) (series candidate) p =
        (valueAt candidate p.2).2 - (valueAt baseline p.1).2 :=
  ⟨adam_value_meaning cfgB settingB lam protocolB rawB augmentationB shuffleB shakeB
      worldB finalB resultB baseline returnedB extractedB p.1,
    adamW_value_meaning cfgC settingC protocolC rawC augmentationC shuffleC shakeC
      worldC finalC resultC candidate returnedC extractedC p.2,
    comparison_actual_iff baseline candidate tolerance p,
    comparison_possible_iff baseline candidate tolerance p,
    comparison_robust_iff baseline candidate tolerance p,
    comparison_error baseline candidate p⟩

end ModernClassifierPairedComparison
