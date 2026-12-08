import AdamW.MetricArithmetic

namespace AdamW.MetricArithmetic.Checks

/-- A real-arithmetic cancellation is invalid for this original batch size. -/
theorem eighty_weighted : BinaryFloat.toRat (replayBatch 79 80).weighted =
    some (100 - (25 : Rat) / 2 ^ 46) := by decide +kernel

theorem eighty_not_exact : BinaryFloat.toRat (replayBatch 79 80).weighted ≠
    some (100 : Rat) := by decide +kernel

/-- Exhaustive bounded statements about the specified original batch sizes. -/
theorem weighted_exact_16 : ∀ correct : Fin 17,
    BinaryFloat.toRat (replayBatch correct.val 16).weighted =
      some ((100 * (16 - correct.val) : Nat) : Rat) := by decide +kernel

theorem weighted_exact_128 : ∀ correct : Fin 129,
    BinaryFloat.toRat (replayBatch correct.val 128).weighted =
      some ((100 * (128 - correct.val) : Nat) : Rat) := by decide +kernel

def oneError : BatchInput := ⟨80, 79, by decide, by decide⟩

def captured : StepWords :=
  ⟨initial, replayBatch 79 80, advance initial oneError⟩

def finalWord : Scalar := replayFinal [oneError]

example : (checkMetric [oneError] [captured] finalWord).isSome = true := by decide +kernel

example : checkMetric [oneError] [] finalWord = none := by decide +kernel

/-- Replacing the supplied percentage by the exact count formula is rejected. -/
example : checkMetric [oneError]
    [{ captured with batch := { captured.batch with weighted := nat64 100 } }]
    finalWord = none := by decide +kernel

end AdamW.MetricArithmetic.Checks
