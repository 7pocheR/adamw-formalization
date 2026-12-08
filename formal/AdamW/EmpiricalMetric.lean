import AdamW.EmpiricalScoredBatches
import AdamW.MetricArithmetic
import Mathlib.Algebra.BigOperators.Fin

/-! Couple the ordered scalar model to the exact counts of accepted original
scored rows. Finite batch indices give the supplied observation order; no loader
scheduling law or native-library implementation theorem is inferred. -/

namespace AdamW.EmpiricalMetric

open EmpiricalTensor Scoring

variable {n classes batches : Nat}

def orderedInputs (B : BatchPartition n batches) (expected : EvaluationSet n classes)
    (predictions : RankedPredictions n classes) (metric : ClassificationMetric) :
    List MetricArithmetic.BatchInput :=
  List.ofFn (fun b => MetricArithmetic.BatchInput.ofCounts
    (checkedCounts (B.evaluationSet expected b) (B.predictions predictions b)) metric)

theorem orderedInputs_examples (B : BatchPartition n batches)
    (expected : EvaluationSet n classes) (predictions : RankedPredictions n classes)
    (metric : ClassificationMetric) :
    MetricArithmetic.totalExamples (orderedInputs B expected predictions metric) = n := by
  unfold MetricArithmetic.totalExamples orderedInputs
  rw [List.map_ofFn, List.sum_ofFn]
  exact B.total_size

theorem orderedInputs_errors (B : BatchPartition n batches)
    (expected : EvaluationSet n classes) (predictions : RankedPredictions n classes)
    (metric : ClassificationMetric) :
    MetricArithmetic.totalErrors (orderedInputs B expected predictions metric) =
      errorCount metric expected predictions := by
  unfold MetricArithmetic.totalErrors orderedInputs
  rw [List.map_ofFn, List.sum_ofFn]
  change (∑ b, ((checkedCounts (B.evaluationSet expected b) (B.predictions predictions b)).examples -
    (MetricArithmetic.BatchInput.ofCounts
      (checkedCounts (B.evaluationSet expected b) (B.predictions predictions b)) metric).correct)) = _
  simp_rw [MetricArithmetic.BatchInput.ofCounts_errors]
  exact B.sum_errorCount metric expected predictions

theorem orderedInputs_exactPercent (B : BatchPartition n batches)
    (expected : EvaluationSet n classes) (predictions : RankedPredictions n classes)
    (metric : ClassificationMetric) :
    MetricArithmetic.exactPercent (orderedInputs B expected predictions metric) =
      100 * (checkedCounts expected predictions).rate metric := by
  rw [MetricArithmetic.exactPercent, orderedInputs_examples, orderedInputs_errors,
    rate_eq_errorCount]
  ring

/-- All observed scalar words are checked against the same accepted rows.
The exact and modeled numerical metrics are both retained in the result. -/
def projectMetric (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor) (metric : ClassificationMetric)
    (words : List MetricArithmetic.StepWords) (final : MetricArithmetic.Scalar) :
    Option MetricArithmetic.Result :=
  match EmpiricalScoredBatches.projectObservation expected sizes identifiers indices targets ranks scores with
  | none => none
  | some predictions =>
      match EmpiricalBatches.projectPartition sizes indices with
      | none => none
      | some B => MetricArithmetic.checkMetric
          (orderedInputs B expected predictions metric) words final

theorem projectMetric_sound (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor) (metric : ClassificationMetric)
    (words : List MetricArithmetic.StepWords) (final : MetricArithmetic.Scalar)
    (result : MetricArithmetic.Result)
    (accepted : projectMetric expected sizes identifiers indices targets ranks scores
      metric words final = some result) :
    ∃ (predictions : RankedPredictions n classes) (B : BatchPartition n batches),
      EmpiricalScoredBatches.projectObservation expected sizes identifiers indices targets ranks scores =
        some predictions ∧
      EmpiricalBatches.projectPartition sizes indices = some B ∧
      words.length = batches ∧
      final = MetricArithmetic.replayFinal (orderedInputs B expected predictions metric) ∧
      result.originalWord = final ∧ BinaryFloat.toRat final = some result.value ∧
      result.exact = 100 * (checkedCounts expected predictions).rate metric ∧
      result.discrepancy = result.value - result.exact := by
  unfold projectMetric at accepted
  cases hp : EmpiricalScoredBatches.projectObservation expected sizes identifiers indices targets ranks scores with
  | none => simp [hp] at accepted
  | some predictions =>
      simp only [hp] at accepted
      cases hb : EmpiricalBatches.projectPartition sizes indices with
      | none => simp [hb] at accepted
      | some B =>
          simp only [hb] at accepted
          obtain ⟨_positive, length, finalMatch, original, value, exactMetric, discrepancy⟩ :=
            MetricArithmetic.checkMetric_sound _ _ _ _ accepted
          refine ⟨predictions, B, rfl, rfl, ?_, finalMatch, original, value,
            exactMetric.trans (orderedInputs_exactPercent _ _ _ _), discrepancy⟩
          simpa only [orderedInputs, List.length_ofFn] using length

end AdamW.EmpiricalMetric
