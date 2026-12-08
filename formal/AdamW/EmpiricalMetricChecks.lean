import AdamW.EmpiricalMetric
import AdamW.EmpiricalScoredBatchesChecks

/-! Generated scalar words for the synthetic original rows. These fixtures
are modeled examples, not captured observations of a native execution. -/

namespace AdamW.EmpiricalMetric.Checks

open EmpiricalBatches.Checks EmpiricalScoredBatches.Checks MetricArithmetic

def firstInput : BatchInput := ⟨2, 1, by decide, by decide⟩
def secondInput : BatchInput := ⟨1, 0, by decide, by decide⟩
def middleState : State := advance initial firstInput
def finalState : State := advance middleState secondInput

def firstStep : StepWords := ⟨initial, replayBatch 1 2, middleState⟩
def secondStep : StepWords := ⟨middleState, replayBatch 0 1, finalState⟩
def finalWord : Scalar := div64 finalState.sum finalState.counter

def result : Option Result :=
  projectMetric expected sizes identifiers indices targets ranks tiedScores
    .top1 [firstStep, secondStep] finalWord

example : result.isSome = true := by decide +kernel

example : result.map Result.exact = some (200 / 3 : Rat) := by decide +kernel

/-- The binary64 value is retained separately from the exact rational rate. -/
example : result.map (fun r => decide (r.value = r.exact)) = some false := by decide +kernel

example : projectMetric expected sizes identifiers indices targets ranks tiedScores
    .top1 [firstStep] finalWord = none := by decide +kernel

/-- Reordering captured steps does not reorder their stated incoming states. -/
example : projectMetric expected sizes identifiers indices targets ranks tiedScores
    .top1 [secondStep, firstStep] finalWord = none := by decide +kernel

example : projectMetric expected sizes identifiers indices targets ranks tiedScores
    .top1 [firstStep, secondStep] (nat64 0) = none := by decide +kernel

end AdamW.EmpiricalMetric.Checks
