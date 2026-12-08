import AdamW.EmpiricalScoredBatches
import AdamW.EmpiricalBatchesChecks

namespace AdamW.EmpiricalScoredBatches.Checks

open EmpiricalTensor EmpiricalBatches.Checks

def scoreMatrix (rows : Nat) (words : List Nat) : Tensor where
  descriptor := ⟨.binary32, [rows, 6], [6, 1], 1, words.length⟩
  storage := words.flatMap (encodeLittleEndian 4)

def tiedScores (b : Fin 2) : Tensor :=
  scoreMatrix (sizes b) (List.replicate (sizes b * 6) 0)

def counts : Option ClassificationCounts :=
  projectCounts expected sizes identifiers indices targets ranks tiedScores

example : counts.map (fun c => (c.examples, c.top1Errors, c.top5Errors)) =
    some (3, 2, 1) := by decide +kernel

/-- The singleton batch and the two-row batch carry their actual example weights. -/
example : counts.map (fun c => (c.top1Rate, c.top5Rate)) =
    some ((2 / 3 : Rat), (1 / 3 : Rat)) := by decide +kernel

/-- A NaN in an omitted class is still read and rejected. -/
example : (projectCounts expected sizes identifiers indices targets ranks
    (fun b => if b = 0 then
      scoreMatrix 2 ([0, 0, 0, 0, 0, 2143289344] ++ List.replicate 6 0)
      else tiedScores b)).isSome = false := by decide +kernel

end AdamW.EmpiricalScoredBatches.Checks
