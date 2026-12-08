import AdamW.BinaryFloatWiden
import AdamW.LossArithmetic
import AdamW.EmpiricalClassification

/-! Original CUDA-single criterion words, their supplied Lua scalar words,
declared batch positions/sizes and ordered epoch loss aggregation. The source
criterion producer, native casts and record origin remain separate obligations.
No supplied mean or desired comparison enters the exact reference quantity. -/

namespace AdamW.EmpiricalLoss

open ExperimentComparisons EmpiricalClassification

structure RawBatch where
  epoch : Nat
  ordinal : Nat
  examples : Nat
  epochWord : MetricArithmetic.Scalar
  iterationWord : MetricArithmetic.Scalar
  sizeWord : MetricArithmetic.Scalar
  criterion : BinaryFloat.Word BinaryFloat.binary32
  scalar : MetricArithmetic.Scalar
  deriving DecidableEq, Repr

/-- The loader yields its counter after incrementing it, so its first batch
number is one. The declared chronological ordinal is zero-based. The original
size word must also be the exact count conversion used in loss aggregation. -/
def NativeWords (raw : RawBatch) : Prop :=
  BinaryFloat.toRat raw.epochWord = some (raw.epoch : Rat) ∧
  BinaryFloat.toRat raw.iterationWord = some ((raw.ordinal + 1 : Nat) : Rat) ∧
  raw.sizeWord = MetricArithmetic.nat64 raw.examples ∧
  BinaryFloat.toRat raw.sizeWord = some (raw.examples : Rat)

instance (raw : RawBatch) : Decidable (NativeWords raw) := by
  unfold NativeWords
  infer_instance

/-- Original position, count, criterion and Lua scalar words are retained.
Criterion widening checks preserve zero signs. -/
def readBatch (epoch ordinal size : Nat) (raw : RawBatch) : Option LossArithmetic.Input :=
  if domain : raw.epoch = epoch ∧ raw.ordinal = ordinal ∧ raw.examples = size ∧ 0 < size then
    if NativeWords raw then
      if BinaryFloat.checkWiden raw.criterion raw.scalar then
        match decoded : BinaryFloat.toRat raw.scalar with
        | none => none
        | some value => some ⟨size, raw.scalar, value, domain.2.2.2, decoded⟩
      else none
    else none
  else none

theorem readBatch_sound (epoch ordinal size : Nat) (raw : RawBatch)
    (input : LossArithmetic.Input) (accepted : readBatch epoch ordinal size raw = some input) :
    raw.epoch = epoch ∧ raw.ordinal = ordinal ∧ raw.examples = size ∧ 0 < size ∧
    input.examples = size ∧ input.loss = raw.scalar ∧
    BinaryFloat.checkWiden raw.criterion raw.scalar = true ∧
    BinaryFloat.toRat raw.criterion = some input.value ∧
    (BinaryFloat.unpack raw.scalar).sign = (BinaryFloat.unpack raw.criterion).sign := by
  unfold readBatch at accepted
  split_ifs at accepted with domain native widened
  split at accepted
  · cases accepted
  · rename_i value decoded
    cases Option.some.inj accepted
    have widening := BinaryFloat.checkWiden_sound _ _ widened
    exact ⟨domain.1, domain.2.1, domain.2.2.1, domain.2.2.2, rfl, rfl,
      widened, widening.2.2.1.symm.trans decoded, widening.2.2.2⟩

theorem readBatch_native_words (epoch ordinal size : Nat) (raw : RawBatch)
    (input : LossArithmetic.Input) (accepted : readBatch epoch ordinal size raw = some input) :
    NativeWords raw := by
  unfold readBatch at accepted
  split_ifs at accepted with domain native widened
  exact native

def projectEntry (epoch ordinal size : Nat) (entry : ResultEntry RawBatch) :
    Option LossArithmetic.Input :=
  entry.acceptedValue.bind (readBatch epoch ordinal size)

theorem projectEntry_sound (epoch ordinal size : Nat) (entry : ResultEntry RawBatch)
    (input : LossArithmetic.Input)
    (accepted : projectEntry epoch ordinal size entry = some input) :
    entry.status = .complete ∧ ∃ raw, entry.payload = some raw ∧
      readBatch epoch ordinal size raw = some input := by
  unfold projectEntry ResultEntry.acceptedValue at accepted
  split_ifs at accepted with complete
  · cases payload : entry.payload with
    | none => simp [payload] at accepted
    | some raw => exact ⟨complete, raw, rfl, by simpa [payload] using accepted⟩
  · simp at accepted

variable {batches : Nat}

structure Projected (batches : Nat) where
  inputs : Fin batches → LossArithmetic.Input
  metric : LossArithmetic.Result

/-- Every declared batch is checked before the final aggregate. Failed or
missing rows are not removed, and both trace lengths are checked independently. -/
def projectEpoch (epoch : Nat) (sizes : Fin batches → Nat)
    (entries : Fin batches → ResultEntry RawBatch) (words : List LossArithmetic.StepWords)
    (final : MetricArithmetic.Scalar) : Option (Projected batches) :=
  match collectFin (fun b => projectEntry epoch b.val (sizes b) (entries b)) with
  | none => none
  | some inputs =>
      (LossArithmetic.checkLoss (List.ofFn inputs) words final).map (fun result => ⟨inputs, result⟩)

theorem projectEpoch_sound (epoch : Nat) (sizes : Fin batches → Nat)
    (entries : Fin batches → ResultEntry RawBatch) (words : List LossArithmetic.StepWords)
    (final : MetricArithmetic.Scalar) (result : Projected batches)
    (accepted : projectEpoch epoch sizes entries words final = some result) :
    (∀ b, projectEntry epoch b.val (sizes b) (entries b) = some (result.inputs b)) ∧
    LossArithmetic.checkLoss (List.ofFn result.inputs) words final = some result.metric := by
  unfold projectEpoch at accepted
  cases hi : collectFin (fun b => projectEntry epoch b.val (sizes b) (entries b)) with
  | none => simp [hi] at accepted
  | some inputs =>
      simp only [hi] at accepted
      cases hm : LossArithmetic.checkLoss (List.ofFn inputs) words final with
      | none => simp [hm] at accepted
      | some metric =>
          simp only [hm, Option.map_some, Option.some.injEq] at accepted
          cases accepted
          exact ⟨(collectFin_eq_some _ _).mp hi, hm⟩

theorem projectEpoch_original_batches (epoch : Nat) (sizes : Fin batches → Nat)
    (entries : Fin batches → ResultEntry RawBatch) (words : List LossArithmetic.StepWords)
    (final : MetricArithmetic.Scalar) (result : Projected batches)
    (accepted : projectEpoch epoch sizes entries words final = some result) (b : Fin batches) :
    (entries b).status = .complete ∧ ∃ raw, (entries b).payload = some raw ∧
      raw.epoch = epoch ∧ raw.ordinal = b.val ∧ raw.examples = sizes b ∧
      (result.inputs b).examples = sizes b ∧ (result.inputs b).loss = raw.scalar ∧
      BinaryFloat.toRat raw.criterion = some (result.inputs b).value ∧
      BinaryFloat.toRat raw.scalar = some (result.inputs b).value ∧
      BinaryFloat.checkWiden raw.criterion raw.scalar = true ∧
      (BinaryFloat.unpack raw.scalar).sign = (BinaryFloat.unpack raw.criterion).sign := by
  have entry := (projectEpoch_sound _ _ _ _ _ _ accepted).1 b
  obtain ⟨status, raw, payload, read⟩ := projectEntry_sound _ _ _ _ _ entry
  obtain ⟨epochMatch, ordinal, size, _positive, count, scalar, widened, value, sign⟩ :=
    readBatch_sound _ _ _ _ _ read
  refine ⟨status, raw, payload, epochMatch, ordinal, size, count, scalar, value, ?_, widened, sign⟩
  rw [← scalar]
  exact (result.inputs b).decoded

theorem projectEpoch_meanLoss (epoch : Nat) (sizes : Fin batches → Nat)
    (entries : Fin batches → ResultEntry RawBatch) (words : List LossArithmetic.StepWords)
    (final : MetricArithmetic.Scalar) (result : Projected batches)
    (accepted : projectEpoch epoch sizes entries words final = some result) :
    words.length = batches ∧ result.metric.originalWord = final ∧
    BinaryFloat.toRat final = some result.metric.value ∧
    MatchedLoss.meanLoss (LossArithmetic.batches (List.ofFn result.inputs)) =
      some result.metric.exact ∧
    (LossArithmetic.batches (List.ofFn result.inputs)).map MatchedLoss.BatchLoss.examples =
      List.ofFn sizes ∧
    result.metric.discrepancy = result.metric.value - result.metric.exact ∧
    final = LossArithmetic.replayFinal (List.ofFn result.inputs) := by
  have entriesAccepted := (projectEpoch_sound _ _ _ _ _ _ accepted).1
  have metricAccepted := (projectEpoch_sound _ _ _ _ _ _ accepted).2
  obtain ⟨_nonempty, length, replay, original, value, mean, discrepancy, _trace⟩ :=
    LossArithmetic.checkLoss_sound _ _ _ _ metricAccepted
  refine ⟨by simpa only [List.length_ofFn] using length, original, value, mean, ?_,
    discrepancy, replay⟩
  rw [LossArithmetic.batches_sizes, List.map_ofFn]
  congr 1
  funext b
  obtain ⟨_status, raw, _payload, read⟩ := projectEntry_sound _ _ _ _ _ (entriesAccepted b)
  exact (readBatch_sound _ _ _ raw _ read).2.2.2.2.1

theorem projectEpoch_native_words (epoch : Nat) (sizes : Fin batches → Nat)
    (entries : Fin batches → ResultEntry RawBatch) (words : List LossArithmetic.StepWords)
    (final : MetricArithmetic.Scalar) (result : Projected batches)
    (accepted : projectEpoch epoch sizes entries words final = some result) (b : Fin batches) :
    (entries b).status = .complete ∧ ∃ raw, (entries b).payload = some raw ∧
      BinaryFloat.toRat raw.epochWord = some (epoch : Rat) ∧
      BinaryFloat.toRat raw.iterationWord = some ((b.val + 1 : Nat) : Rat) ∧
      raw.sizeWord = MetricArithmetic.nat64 (sizes b) ∧
      BinaryFloat.toRat raw.sizeWord = some (sizes b : Rat) := by
  have entry := (projectEpoch_sound _ _ _ _ _ _ accepted).1 b
  obtain ⟨status, raw, payload, read⟩ := projectEntry_sound _ _ _ _ _ entry
  have meaning := readBatch_native_words _ _ _ _ _ read
  have positions := readBatch_sound _ _ _ _ _ read
  exact ⟨status, raw, payload, by simpa [NativeWords, positions.1,
    positions.2.1, positions.2.2.1] using meaning⟩

end AdamW.EmpiricalLoss
