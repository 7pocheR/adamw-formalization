import AdamW.EmpiricalClassification

/-! Synthetic storage fixtures establish nonvacuous acceptance and rejection.
They are not observations of the released program. -/

namespace AdamW.EmpiricalClassification.Checks

open EmpiricalTensor

def oneExample (target : Fin 6) : EvaluationSet 1 6 where
  nonempty := by decide
  exampleId _ := "synthetic-example"
  uniqueIds := by intro a b _; exact Subsingleton.elim a b
  target _ := target

def targetTensor (value : Nat) : Tensor where
  descriptor := ⟨.int32, [1], [1], 1, 1⟩
  storage := encodeLittleEndian 4 value

def rankTensor (values : List Nat) : Tensor where
  descriptor := ⟨.int64, [1, 5], [5, 1], 1, values.length⟩
  storage := values.flatMap (encodeLittleEndian 8)

def countFields (set : EvaluationSet 1 6) (targets ranks : Tensor) :
    Option (Nat × Nat × Nat) :=
  (projectCounts set targets ranks).map
    (fun counts => (counts.examples, counts.top1Errors, counts.top5Errors))

example : countFields (oneExample 0) (targetTensor 1)
    (rankTensor [1, 2, 3, 4, 5]) = some (1, 0, 0) := by decide +kernel

example : countFields (oneExample 5) (targetTensor 6)
    (rankTensor [1, 2, 3, 4, 5]) = some (1, 1, 1) := by decide +kernel

example : countFields (oneExample 0) (targetTensor 1)
    (rankTensor [2, 1, 3, 4, 5]) = some (1, 1, 0) := by decide +kernel

example : countFields (oneExample 0) (targetTensor 2)
    (rankTensor [1, 2, 3, 4, 5]) = none := by decide +kernel

example : countFields (oneExample 0) (targetTensor 1)
    (rankTensor [1, 1, 3, 4, 5]) = none := by decide +kernel

example : countFields (oneExample 0) (targetTensor 1)
    (rankTensor [0, 2, 3, 4, 5]) = none := by decide +kernel

example : countFields (oneExample 0) (targetTensor 1)
    (rankTensor [1, 2, 3, 4]) = none := by decide +kernel

def zeroOffsetTargets : Tensor :=
  { targetTensor 1 with
    descriptor := { (targetTensor 1).descriptor with storageOffset := 0 } }

/-- Raw-reader success is weaker than whole-tensor acceptance. -/
example : nativeRead zeroOffsetTargets 6 [0] = .ok (0 : Fin 6) := by decide +kernel

example : countFields (oneExample 0) zeroOffsetTargets
    (rankTensor [1, 2, 3, 4, 5]) = none := by decide +kernel

end AdamW.EmpiricalClassification.Checks
