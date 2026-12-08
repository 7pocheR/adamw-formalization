import AdamW.BinaryCheckpointScan

/-! Synthetic word-preservation and strict-selection checks. These are finite
pure-model examples, not observations of native or historical executions. -/

namespace AdamW.BinaryCheckpointScan.Checks

open BinaryFloat (Word binary64)
open BinaryFloat.Examples

structure Checkpoint where
  epoch : Nat
  top1 : Word binary64
  top5 : Word binary64
  deriving DecidableEq

def negativeZeroFirst : Checkpoint := ⟨4, zero64 .negative, one64⟩
def positiveZeroLater : Checkpoint := ⟨5, zero64 .positive, zero64 .positive⟩
def positiveZeroFirst : Checkpoint := ⟨4, zero64 .positive, one64⟩
def negativeZeroLater : Checkpoint := ⟨5, zero64 .negative, zero64 .positive⟩
def initialOne : Checkpoint := ⟨3, one64, zero64 .positive⟩

/-- A later, numerically better paired metric does not break an equal top-1
tie. The earlier negative-zero word and both original fields survive. -/
theorem negative_zero_tie_preserves_pair :
    run Checkpoint.top1 [negativeZeroFirst, positiveZeroLater] = some negativeZeroFirst ∧
    fromInfinity Checkpoint.top1 [negativeZeroFirst, positiveZeroLater] =
      ⟨zero64 .negative, some negativeZeroFirst⟩ ∧
    checkedRun Checkpoint.top1 [negativeZeroFirst, positiveZeroLater] =
      some ⟨zero64 .negative, some negativeZeroFirst⟩ := by
  decide +kernel

theorem positive_zero_tie_preserves_pair :
    fromInfinity Checkpoint.top1 [positiveZeroFirst, negativeZeroLater] =
      ⟨zero64 .positive, some positiveZeroFirst⟩ := by
  decide +kernel

theorem strict_improvement_then_paired_tie :
    checkedRun Checkpoint.top1 [initialOne, positiveZeroFirst, negativeZeroLater] =
      some ⟨zero64 .positive, some positiveZeroFirst⟩ := by
  decide +kernel

theorem negative_value_is_selected :
    fromInfinity (id : Word binary64 → Word binary64)
      [one64, BinaryFloat.flipSign one64, zero64 .positive] =
      ⟨BinaryFloat.flipSign one64, some (BinaryFloat.flipSign one64)⟩ := by
  decide +kernel

theorem least_subnormal_beats_sentinel :
    BinaryFloat.lt64 leastSubnormal64 positiveInfinity = true :=
  lt_positiveInfinity leastSubnormal64 _ leastSubnormal64_spec.2.2

def threeWords (i : Fin 3) : Word binary64 :=
  if i.val = 0 then one64 else if i.val = 1 then zero64 .positive else zero64 .negative

theorem indexed_first_tie : indexed Finset.univ threeWords = some (1 : Fin 3) := by
  decide +kernel

theorem indexed_eligibility_is_retained :
    indexed ({0, 2} : Finset (Fin 3)) threeWords = some (2 : Fin 3) := by
  decide +kernel

/-- Empty accepted input is distinct from a rejected nonfinite input. -/
theorem empty_retains_sentinel :
    checkedRun (id : Word binary64 → Word binary64) [] = some initial ∧
      (fromInfinity (id : Word binary64 → Word binary64) []).word = positiveInfinity ∧
      BinaryFloat.toRat positiveInfinity = none :=
  ⟨rfl, rfl, positiveInfinity_no_value⟩

theorem rejects_nan_and_both_infinities :
    checkedRun (id : Word binary64 → Word binary64) [one64, nan64a] = none ∧
    checkedRun (id : Word binary64 → Word binary64) [nan64b, one64] = none ∧
    checkedRun (id : Word binary64 → Word binary64) [infinity64 .positive] = none ∧
    checkedRun (id : Word binary64 → Word binary64) [infinity64 .negative] = none := by
  decide +kernel

end AdamW.BinaryCheckpointScan.Checks
