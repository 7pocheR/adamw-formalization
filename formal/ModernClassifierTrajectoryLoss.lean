import ModernClassifierTrainedMeasurement
import ModernBinaryTop1
import AdamW.MatchedLoss

/-!
# Exact interpretation of recorded classifier batch losses

The scalar in each returned `StepRecord` is read with `Tensor.item` and decoded
by FloatLib's binary32 rational decoder. Sizes, order, zeros and repeated records
are retained. The first invalid record stops decoding; an empty segment is also
rejected. The existing `MatchedLoss.meanLoss` is applied to the entire accepted
list, weighting each already-rounded batch objective by its recorded size.

This is an exact rational measurement of stored binary32 objectives along a
training trajectory, not final-model risk, exact-real network arithmetic, a
native logging algorithm, or historical Lua binary64 accumulation. No rounding
agreement with another accumulation is asserted. A supplied segment is not
automatically an epoch; loader, schedule, segment and dataset association remain
separate obligations. Pairing loss and test error establishes no comparison,
matching rule or empirical advantage.

The projection below is pure. It neither reruns training nor consumes random
state. The imported whole-action theorems concern actual training IO, whose
mutable runtime random consumption is distinct from deterministic coefficient
preparation and its returned seed/counter.
-/

namespace ModernClassifierTrajectoryLoss

open Spec TorchLean TorchLean.Data
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter advance)
open ModernClassifierSeededSequence (DataBatch prepare)
open ModernClassifierMeasurement (ImageSample MeasurementFailure)
open ModernClassifierTrainedMeasurement
open AdamW.MatchedLoss

/-- Exact rational interpretation of the scalar actually stored in the record. -/
def lossValue? (record : StepRecord) : Option ℚ :=
  ModernBinaryTop1.scoreValue? record.loss.item

theorem lossValue?_nonfinite (record : StepRecord) :
    lossValue? record = none ↔
      FloatLib.Floats.ExecFloat.Binary.isNaN record.loss.item = true ∨
        FloatLib.Floats.ExecFloat.Binary.isInfinite record.loss.item = true :=
  ModernBinaryTop1.toRat?_eq_none_iff_isNaN_or_isInfinite record.loss.item

/-- Empty-list detection does not require equality of tensor-valued records. -/
local instance (records : List StepRecord) : Decidable (records = []) :=
  match records with
  | [] => isTrue rfl
  | _ :: _ => isFalse (by intro h; cases h)

inductive RecordFailure where
  | nonpositiveSize
  | nonfiniteLoss
  deriving DecidableEq, Repr

inductive Failure where
  | empty
  | record (index : Nat) (reason : RecordFailure)
  deriving DecidableEq, Repr

/-- Size is checked first. Since sizes are natural numbers, nonpositive means zero. -/
def decodeOne (record : StepRecord) : Except RecordFailure BatchLoss :=
  if record.size = 0 then .error .nonpositiveSize
  else
    match lossValue? record with
    | none => .error .nonfiniteLoss
    | some value => .ok { examples := record.size, value := value }

/-- Forget only the diagnostic, for reuse of the existing partial-list theorems. -/
def accepted? (record : StepRecord) : Option BatchLoss :=
  match decodeOne record with
  | .error _ => none
  | .ok batch => some batch

theorem accepted?_ok_iff (record : StepRecord) (batch : BatchLoss) :
    accepted? record = some batch ↔ decodeOne record = .ok batch := by
  cases h : decodeOne record <;> simp [accepted?, h]

theorem decodeOne_ok {record : StepRecord} {batch : BatchLoss}
    (success : decodeOne record = .ok batch) :
    0 < record.size ∧ batch.examples = record.size ∧
      lossValue? record = some batch.value := by
  by_cases hz : record.size = 0
  · simp [decodeOne, hz] at success
  · cases hv : lossValue? record with
    | none => simp [decodeOne, hz, hv] at success
    | some value =>
        have same : ({ examples := record.size, value := value } : BatchLoss) = batch := by
          simpa only [decodeOne, if_neg hz, hv, Except.ok.injEq] using success
        cases same
        exact ⟨Nat.pos_of_ne_zero hz, rfl, rfl⟩

theorem decodeOne_nonpositive_iff (record : StepRecord) :
    decodeOne record = .error .nonpositiveSize ↔ record.size = 0 := by
  by_cases hz : record.size = 0
  · simp [decodeOne, hz]
  · cases hv : lossValue? record <;> simp [decodeOne, hz, hv]

theorem decodeOne_nonfinite_iff (record : StepRecord) :
    decodeOne record = .error .nonfiniteLoss ↔
      record.size ≠ 0 ∧ lossValue? record = none := by
  by_cases hz : record.size = 0
  · simp [decodeOne, hz]
  · cases hv : lossValue? record <;> simp [decodeOne, hz, hv]

/-- Decode in original order, carrying the original zero-based position. -/
def decodeFrom (offset : Nat) : List StepRecord → Except Failure (List BatchLoss)
  | [] => .ok []
  | record :: records =>
      match decodeOne record with
      | .error reason => .error (.record offset reason)
      | .ok batch =>
          match decodeFrom (offset + 1) records with
          | .error failure => .error failure
          | .ok batches => .ok (batch :: batches)

/-- A successful diagnostic decode is the existing complete partial-list decode. -/
theorem decodeFrom_decodes (records : List StepRecord) (offset : Nat)
    (batches : List BatchLoss) (success : decodeFrom offset records = .ok batches) :
    ModernBinaryTop1.decodeAll accepted? records = some batches := by
  induction records generalizing offset batches with
  | nil =>
      simp only [decodeFrom, Except.ok.injEq] at success
      subst batches
      rfl
  | cons record records ih =>
      cases head : decodeOne record with
      | error reason => simp [decodeFrom, head] at success
      | ok batch =>
          cases tail : decodeFrom (offset + 1) records with
          | error failure => simp [decodeFrom, head, tail] at success
          | ok rest =>
              have same : batch :: rest = batches := by
                simpa only [decodeFrom, head, tail, Except.ok.injEq] using success
              subst batches
              exact ModernBinaryTop1.decodeAll_cons_some
                ((accepted?_ok_iff record batch).2 head) (ih (offset + 1) rest tail)

/-- Every failure identifies the first rejected original record: the entire prefix
decoded successfully, and the indexed record gives exactly the retained reason. -/
theorem decodeFrom_first_failure (records : List StepRecord) (offset : Nat)
    (failure : Failure) (failed : decodeFrom offset records = .error failure) :
    ∃ beforeRecords record suffix accepted index reason,
      records = beforeRecords ++ record :: suffix ∧
      decodeFrom offset beforeRecords = .ok accepted ∧
      index = offset + beforeRecords.length ∧
      decodeOne record = .error reason ∧ failure = .record index reason := by
  induction records generalizing offset with
  | nil => simp [decodeFrom] at failed
  | cons record records ih =>
      cases head : decodeOne record with
      | error reason =>
          have same : Failure.record offset reason = failure := by
            simpa only [decodeFrom, head, Except.error.injEq] using failed
          exact ⟨[], record, records, [], offset, reason, rfl, rfl,
            by simp, head, same.symm⟩
      | ok batch =>
          cases tail : decodeFrom (offset + 1) records with
          | ok rest => simp [decodeFrom, head, tail] at failed
          | error tailFailure =>
              have same : tailFailure = failure := by
                simpa only [decodeFrom, head, tail, Except.error.injEq] using failed
              have tailFailed : decodeFrom (offset + 1) records = .error failure :=
                tail.trans (congrArg Except.error same)
              obtain ⟨beforeRecords, bad, suffix, accepted, index, reason,
                shape, before, position, rejected, retained⟩ := ih (offset + 1) tailFailed
              refine ⟨record :: beforeRecords, bad, suffix, batch :: accepted, index, reason,
                ?_, ?_, ?_, rejected, retained⟩
              · simp only [List.cons_append, shape]
              · simp only [decodeFrom, head, before]
              · simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
                  using position

/-- Positive sizes and both exact sums are inherited from this same decoded list. -/
theorem decoded_totals (records : List StepRecord) (batches : List BatchLoss)
    (decoded : ModernBinaryTop1.decodeAll accepted? records = some batches) :
    (∀ batch ∈ batches, 0 < batch.examples) ∧
      totalExamples batches = (records.map StepRecord.size).sum ∧
      weightedTotal batches =
        ((records.zip batches).map (fun pair => (pair.1.size : ℚ) * pair.2.value)).sum := by
  induction records generalizing batches with
  | nil =>
      simp only [ModernBinaryTop1.decodeAll, Option.some.injEq] at decoded
      subst batches
      simp [totalExamples, weightedTotal]
  | cons record records ih =>
      obtain ⟨batch, rest, head, tail, rfl⟩ :=
        ModernBinaryTop1.decodeAll_cons_eq_some decoded
      obtain ⟨positive, size, _⟩ :=
        decodeOne_ok ((accepted?_ok_iff record batch).1 head)
      obtain ⟨restPositive, restSize, restTotal⟩ := ih rest tail
      refine ⟨?_, ?_, ?_⟩
      · intro b member
        rcases List.mem_cons.mp member with same | member
        · subst b
          simpa only [size] using positive
        · exact restPositive b member
      · simp [totalExamples, size, restSize]
      · simp [weightedTotal, size, restTotal]

theorem decoded_valid {records : List StepRecord} {batches : List BatchLoss}
    (nonempty : records ≠ [])
    (decoded : ModernBinaryTop1.decodeAll accepted? records = some batches) :
    validBatches batches := by
  refine ⟨?_, (decoded_totals records batches decoded).1⟩
  intro empty
  have length := ModernBinaryTop1.decodeAll_length records batches decoded
  rw [empty] at length
  exact nonempty (List.length_eq_zero_iff.mp length.symm)

/-- Read the existing partial mean only after its domain has been established.
The impossible `none` branch is eliminated by proof, not replaced by a value. -/
def measuredMean (batches : List BatchLoss) (valid : validBatches batches) : ℚ :=
  match h : meanLoss batches with
  | some mean => mean
  | none => False.elim (((meanLoss_eq_none_iff batches).1 h) valid)

theorem measuredMean_spec (batches : List BatchLoss) (valid : validBatches batches) :
    meanLoss batches = some (measuredMean batches valid) := by
  unfold measuredMean
  split
  · simp_all
  · rename_i absent
    exact False.elim (((meanLoss_eq_none_iff batches).1 absent) valid)

/-- The complete decoded list and its existing example-weighted mean, or the
original first failure. No accepted record is filtered or deduplicated. -/
def trajectoryLoss (records : List StepRecord) : Except Failure (List BatchLoss × ℚ) :=
  if empty : records = [] then .error .empty
  else
    match decoded : decodeFrom 0 records with
    | .error failure => .error failure
    | .ok batches => .ok (batches, measuredMean batches
        (decoded_valid empty (decodeFrom_decodes records 0 batches decoded)))

theorem trajectoryLoss_of_failure {records : List StepRecord} {failure : Failure}
    (nonempty : records ≠ []) (failed : decodeFrom 0 records = .error failure) :
    trajectoryLoss records = .error failure := by
  unfold trajectoryLoss
  rw [dif_neg nonempty]
  split <;> simp_all

theorem trajectoryLoss_of_decode {records : List StepRecord} {batches : List BatchLoss}
    {mean : ℚ} (nonempty : records ≠ [])
    (decoded : decodeFrom 0 records = .ok batches) (measured : meanLoss batches = some mean) :
    trajectoryLoss records = .ok (batches, mean) := by
  have valid := decoded_valid nonempty (decodeFrom_decodes records 0 batches decoded)
  have same : measuredMean batches valid = mean :=
    Option.some.inj ((measuredMean_spec batches valid).symm.trans measured)
  unfold trajectoryLoss
  rw [dif_neg nonempty]
  split <;> simp_all

theorem trajectoryLoss_success {records : List StepRecord} {batches : List BatchLoss}
    {mean : ℚ} (returned : trajectoryLoss records = .ok (batches, mean)) :
    records ≠ [] ∧ decodeFrom 0 records = .ok batches ∧ meanLoss batches = some mean := by
  by_cases empty : records = []
  · simp [trajectoryLoss, empty] at returned
  · cases decoded : decodeFrom 0 records with
    | error failure =>
        have produced := trajectoryLoss_of_failure empty decoded
        rw [produced] at returned
        cases returned
    | ok accepted =>
        have valid := decoded_valid empty (decodeFrom_decodes records 0 accepted decoded)
        have produced := trajectoryLoss_of_decode empty decoded (measuredMean_spec accepted valid)
        have pair : (accepted, measuredMean accepted valid) = (batches, mean) :=
          Except.ok.inj (produced.symm.trans returned)
        have sameBatches := congrArg Prod.fst pair
        have sameMean := congrArg Prod.snd pair
        dsimp only at sameBatches sameMean
        subst batches
        exact ⟨empty, rfl, (measuredMean_spec accepted valid).trans (congrArg some sameMean)⟩

theorem trajectoryLoss_failure {records : List StepRecord} {failure : Failure}
    (failed : trajectoryLoss records = .error failure) :
    (records = [] ∧ failure = .empty) ∨
      ∃ beforeRecords record suffix accepted index reason,
        records = beforeRecords ++ record :: suffix ∧
        decodeFrom 0 beforeRecords = .ok accepted ∧ index = beforeRecords.length ∧
        decodeOne record = .error reason ∧ failure = .record index reason := by
  by_cases empty : records = []
  · left
    refine ⟨empty, ?_⟩
    simpa only [trajectoryLoss, dif_pos empty, Except.error.injEq] using failed.symm
  · right
    cases decoded : decodeFrom 0 records with
    | ok accepted =>
        have valid := decoded_valid empty (decodeFrom_decodes records 0 accepted decoded)
        have produced := trajectoryLoss_of_decode empty decoded (measuredMean_spec accepted valid)
        rw [produced] at failed
        cases failed
    | error rejected =>
        have produced := trajectoryLoss_of_failure empty decoded
        have same : rejected = failure := Except.error.inj (produced.symm.trans failed)
        have original : decodeFrom 0 records = .error failure :=
          decoded.trans (congrArg Except.error same)
        simpa only [Nat.zero_add] using decodeFrom_first_failure records 0 failure original

/-- A successful quantity has exact positionwise decoding and the weighted
numerator and denominator of those same returned records. -/
structure LossMeaning (records : List StepRecord) (batches : List BatchLoss) (mean : ℚ) : Prop where
  nonempty : records ≠ []
  decoded : ModernBinaryTop1.decodeAll accepted? records = some batches
  length : batches.length = records.length
  position : ∀ (i : Nat) (hr : i < records.length) (hb : i < batches.length),
    batches[i].examples = records[i].size ∧ lossValue? records[i] = some batches[i].value
  valid : validBatches batches
  measured : meanLoss batches = some mean
  denominator : totalExamples batches = (records.map StepRecord.size).sum
  numerator : weightedTotal batches =
    ((records.zip batches).map (fun pair => (pair.1.size : ℚ) * pair.2.value)).sum
  ratio : mean = weightedTotal batches / (totalExamples batches : ℚ)
  identity : mean * (totalExamples batches : ℚ) = weightedTotal batches

theorem trajectoryLoss_meaning {records : List StepRecord} {batches : List BatchLoss}
    {mean : ℚ} (returned : trajectoryLoss records = .ok (batches, mean)) :
    LossMeaning records batches mean := by
  obtain ⟨nonempty, successful, measured⟩ := trajectoryLoss_success returned
  have decoded := decodeFrom_decodes records 0 batches successful
  have totals := decoded_totals records batches decoded
  refine ⟨nonempty, decoded, ModernBinaryTop1.decodeAll_length records batches decoded,
    ?_, decoded_valid nonempty decoded, measured, totals.2.1, totals.2.2,
    ((meanLoss_eq_some_iff batches mean).1 measured).2.symm,
    meanLoss_defining_identity measured⟩
  intro i hr hb
  exact (decodeOne_ok ((accepted?_ok_iff records[i] batches[i]).1
    (ModernBinaryTop1.decodeAll_getElem records batches decoded i hr hb))).2

/-- The denominator is the sum of original example counts, and every numerator
term uses that original count and its positionwise decoded objective. -/
theorem LossMeaning.record_ratio {records : List StepRecord} {batches : List BatchLoss}
    {mean : ℚ} (meaning : LossMeaning records batches mean) :
    mean =
      ((records.zip batches).map (fun pair => (pair.1.size : ℚ) * pair.2.value)).sum /
        ((records.map StepRecord.size).sum : ℚ) := by
  rw [meaning.ratio, meaning.numerator, meaning.denominator]

theorem LossMeaning.total_positive {records : List StepRecord} {batches : List BatchLoss}
    {mean : ℚ} (meaning : LossMeaning records batches mean) :
    0 < (records.map StepRecord.size).sum := by
  rw [← meaning.denominator]
  exact validBatches_total_pos meaning.valid

/-- Pair the computed trajectory outcome with the entire already-returned result.
The checkpoint measurement `Except`, including its failure, remains independent. -/
def withTrajectory {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    (result : MeasuredResult cfg State n) :
    MeasuredResult cfg State n × Except Failure (List BatchLoss × ℚ) :=
  (result, trajectoryLoss result.1.1.1)

theorem withTrajectory_retains {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    (result : MeasuredResult cfg State n) :
    (withTrajectory result).1 = result ∧
      (withTrajectory result).2 = trajectoryLoss result.1.1.1 := ⟨rfl, rfl⟩

theorem withTrajectory_measurement_failure {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    (trained : TrainedResult cfg State) (failure : MeasurementFailure n) :
    (withTrajectory (trained, .error failure)).1.2 = .error failure := rfl

theorem withTrajectory_meaning {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    {result : MeasuredResult cfg State n} {decoded : List BatchLoss} {mean : ℚ}
    (computed : (withTrajectory result).2 = .ok (decoded, mean)) :
    LossMeaning result.1.1.1 decoded mean :=
  trajectoryLoss_meaning computed

/-! ## Connections to the four actual initialized training actions

Both hypotheses are equations of the existing whole action and its pure
projection. No independent record list or final-model loss is substituted.
These are conditional success consequences, not assertions of execution.
-/

theorem adam_trajectory_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamSetting Binary32) (lam : Binary32)
    (g : SeedCounter) (inputs : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) (next : SeedCounter) (test : ℚ)
    (decoded : List BatchLoss) (mean : ℚ)
    (returned : adamTrainedMeasurement B hB cfg setting lam g inputs name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok test)) s')
    (computed : (withTrajectory (cfg := cfg) (State := AdamFamily Binary32) (n := stream.size)
      (((records, final), next), .ok test)).2 = .ok (decoded, mean)) :
    Chronology (adamOptimize (Δ := SeedCounter) cfg lam)
        (adamAction (Δ := SeedCounter) cfg lam) (adamStart B hB cfg setting)
        (prepare g inputs) s records final s' ∧
      next = Nat.iterate advance inputs.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok test ∧
      (∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        test = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction) ∧
      LossMeaning records decoded mean := by
  have actual := adamTrainedMeasurement_success B hB cfg setting lam g inputs name batchSize
    stream evaluationSet s s' records final next test returned
  exact ⟨actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2,
    withTrajectory_meaning computed⟩

theorem adamW_trajectory_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (setting : AdamWSetting Binary32)
    (g : SeedCounter) (inputs : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter) (test : ℚ)
    (decoded : List BatchLoss) (mean : ℚ)
    (returned : adamWTrainedMeasurement B hB cfg setting g inputs name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok test)) s')
    (computed : (withTrajectory (cfg := cfg) (State := AdamWFamily Binary32) (n := stream.size)
      (((records, final), next), .ok test)).2 = .ok (decoded, mean)) :
    Chronology (adamWOptimize (Δ := SeedCounter) cfg)
        (adamWAction (Δ := SeedCounter) cfg) (adamWStart B hB cfg setting)
        (prepare g inputs) s records final s' ∧
      next = Nat.iterate advance inputs.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok test ∧
      (∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        test = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction) ∧
      LossMeaning records decoded mean := by
  have actual := adamWTrainedMeasurement_success B hB cfg setting g inputs name batchSize
    stream evaluationSet s s' records final next test returned
  exact ⟨actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2,
    withTrajectory_meaning computed⟩

theorem sgd_trajectory_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (inputs : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) (test : ℚ)
    (decoded : List BatchLoss) (mean : ℚ)
    (returned : sgdTrainedMeasurement B hB cfg α lam η β g inputs name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok test)) s')
    (computed : (withTrajectory (cfg := cfg) (State := Optim.MomentumSGD.State) (n := stream.size)
      (((records, final), next), .ok test)).2 = .ok (decoded, mean)) :
    Chronology (sgdOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdAction (Δ := SeedCounter) cfg α lam η) (sgdStart B hB cfg β)
        (prepare g inputs) s records final s' ∧
      next = Nat.iterate advance inputs.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok test ∧
      (∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        test = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction) ∧
      LossMeaning records decoded mean := by
  have actual := sgdTrainedMeasurement_success B hB cfg α lam η β g inputs name batchSize
    stream evaluationSet s s' records final next test returned
  exact ⟨actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2,
    withTrajectory_meaning computed⟩

theorem sgdw_trajectory_success {τ : Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (α lam η β : Binary32)
    (g : SeedCounter) (inputs : List DataBatch) (name : String) (batchSize : Nat)
    (stream : SampleStream (ImageSample τ))
    (evaluationSet : AdamW.EvaluationSet stream.size 10)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) (next : SeedCounter) (test : ℚ)
    (decoded : List BatchLoss) (mean : ℚ)
    (returned : sgdwTrainedMeasurement B hB cfg α lam η β g inputs name batchSize stream evaluationSet s =
      EST.Out.ok (.ok (((records, final), next), .ok test)) s')
    (computed : (withTrajectory (cfg := cfg) (State := Optim.MomentumSGD.State) (n := stream.size)
      (((records, final), next), .ok test)).2 = .ok (decoded, mean)) :
    Chronology (sgdwOptimize (Δ := SeedCounter) cfg α lam η)
        (sgdwAction (Δ := SeedCounter) cfg α lam η) (sgdwStart B hB cfg β)
        (prepare g inputs) s records final s' ∧
      next = Nat.iterate advance inputs.length g ∧
      finalTestError name batchSize stream evaluationSet final = .ok test ∧
      (∃ result : ModernTop1.Evaluation stream.size,
        ModernClassifierMeasurement.checkpointEvaluation name batchSize stream evaluationSet cfg
          final.size final.positive final.tensors = .ok result ∧
        test = AdamW.Execution.Top1FinalMeasurement.rate evaluationSet result.prediction) ∧
      LossMeaning records decoded mean := by
  have actual := sgdwTrainedMeasurement_success B hB cfg α lam η β g inputs name batchSize
    stream evaluationSet s s' records final next test returned
  exact ⟨actual.2.1, actual.2.2.1, actual.2.2.2.1, actual.2.2.2.2,
    withTrajectory_meaning computed⟩

end ModernClassifierTrajectoryLoss
