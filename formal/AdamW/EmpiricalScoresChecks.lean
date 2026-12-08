import AdamW.EmpiricalScores
import AdamW.EmpiricalClassificationChecks

/-! Synthetic binary32 storage fixtures check finite ordering, original ties
and rejection of exceptional values. They assert no native execution. -/

namespace AdamW.EmpiricalScores.Checks

open EmpiricalTensor EmpiricalClassification.Checks

def scoreTensor (words : List Nat) : Tensor where
  descriptor := ⟨.binary32, [1, 6], [6, 1], 1, words.length⟩
  storage := words.flatMap (encodeLittleEndian 4)

def fields (rankValues scoreWords : List Nat) : Option (Nat × Nat × Nat) :=
  (projectScoredPredictions (oneExample 0) (targetTensor 1)
    (rankTensor rankValues) (scoreTensor scoreWords)).map
      (fun predictions =>
        let counts := checkedCounts (oneExample 0) predictions
        (counts.examples, counts.top1Errors, counts.top5Errors))

/-- Equal finite scores retain both possible supplied tie orders. -/
example : fields [1, 2, 3, 4, 5] [0, 0, 0, 0, 0, 0] = some (1, 0, 0) := by
  decide +kernel

example : fields [2, 1, 3, 4, 5] [0, 0, 0, 0, 0, 0] = some (1, 1, 0) := by
  decide +kernel

/-- A tied target omitted from the supplied five remains a miss. -/
example : fields [2, 3, 4, 5, 6] [0, 0, 0, 0, 0, 0] = some (1, 1, 1) := by
  decide +kernel

/-- Class 6 has the unique positive score and cannot be omitted. -/
example : fields [1, 2, 3, 4, 5] [0, 0, 0, 0, 0, 1065353216] = none := by
  decide +kernel

example : fields [2, 1, 3, 4, 5] [1065353216, 0, 0, 0, 0, 0] = none := by
  decide +kernel

/-- Positive infinity and NaN do not enter the finite rational order relation. -/
example : fields [1, 2, 3, 4, 5] [2139095040, 0, 0, 0, 0, 0] = none := by
  decide +kernel

example : fields [1, 2, 3, 4, 5] [2143289344, 0, 0, 0, 0, 0] = none := by
  decide +kernel

example : fields [1, 2, 3, 4, 5] [0, 0, 0, 0, 0] = none := by decide +kernel

end AdamW.EmpiricalScores.Checks
