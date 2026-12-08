import AdamW.LossArithmetic

namespace AdamW.LossArithmetic.Checks

open MetricArithmetic (nat64)

def oneAtTwo : Input := ⟨2, nat64 1, 1, by decide, by decide +kernel⟩
def twoAtOne : Input := ⟨1, nat64 2, 2, by decide, by decide +kernel⟩
def oneAtOne : Input := ⟨1, nat64 1, 1, by decide, by decide +kernel⟩
def largeAtOne : Input := ⟨1, nat64 (2 ^ 53), 2 ^ 53, by decide, by decide +kernel⟩

/-- Synthetic words for the specified model, with each adjacent state retained. -/
def capture : State → List Input → List StepWords
  | _, [] => []
  | state, input :: rest =>
      let next := advance state input
      ⟨state, replayBatch input, next⟩ :: capture next rest

def unequal : List Input := [oneAtTwo, twoAtOne]

theorem unequal_weighting : checkLoss unequal (capture initial unequal) (replayFinal unequal) =
    some ⟨replayFinal unequal, 4 / 3 - 1 / (3 * 2 ^ 52), 4 / 3,
      -(1 / (3 * 2 ^ 52))⟩ := by decide +kernel

theorem unequal_exact_quantity :
    MatchedLoss.meanLoss (batches unequal) = some (4 / 3) := by decide +kernel

/-- Positive finite losses suffice for order-sensitive rounded aggregation. -/
theorem chronological_difference :
    BinaryFloat.toRat (replayFinal [largeAtOne, oneAtOne, oneAtOne]) ≠
      BinaryFloat.toRat (replayFinal [oneAtOne, oneAtOne, largeAtOne]) := by decide +kernel

example : (checkLoss [largeAtOne, oneAtOne, oneAtOne]
    (capture initial [largeAtOne, oneAtOne, oneAtOne])
    (replayFinal [largeAtOne, oneAtOne, oneAtOne])).isSome = true := by decide +kernel

example : checkLoss unequal [] (replayFinal unequal) = none := by decide +kernel

example : checkLoss unequal (capture initial unequal.reverse) (replayFinal unequal) = none := by
  decide +kernel

example : checkLoss unequal (capture initial (unequal ++ [oneAtOne])) (replayFinal unequal) =
    none := by decide +kernel

example : checkLoss [] [] (nat64 0) = none := by decide +kernel

end AdamW.LossArithmetic.Checks
