import AdamW.EmpiricalBatches
import Mathlib.Tactic.FinCases

/-! Synthetic unequal batches check original row placement, exact coverage and
independent identifier agreement. They are not experimental observations. -/

namespace AdamW.EmpiricalBatches.Checks

open EmpiricalTensor

def expected : EvaluationSet 3 6 where
  nonempty := by decide
  exampleId i := if i = 0 then "e0" else if i = 1 then "e1" else "e2"
  uniqueIds := by
    intro i j
    fin_cases i <;> fin_cases j <;> decide
  target _ := 0

def sizes (b : Fin 2) : Nat := if b = 0 then 2 else 1

def integerVector (dtype : DType) (values : List Nat) : Tensor where
  descriptor := ⟨dtype, [values.length], [1], 1, values.length⟩
  storage := values.flatMap (encodeLittleEndian dtype.width)

def rankMatrix (rows : Nat) (values : List Nat) : Tensor where
  descriptor := ⟨.int64, [rows, 5], [5, 1], 1, values.length⟩
  storage := values.flatMap (encodeLittleEndian 8)

def indices (b : Fin 2) : Tensor :=
  integerVector .int64 (if b = 0 then [3, 1] else [2])

def identifiers (b : Fin 2) : List String :=
  if b = 0 then ["e2", "e0"] else ["e1"]

def targets (b : Fin 2) : Tensor :=
  integerVector .int32 (if b = 0 then [1, 1] else [1])

def ranks (b : Fin 2) : Tensor :=
  if b = 0 then rankMatrix 2 [2, 1, 3, 4, 5, 1, 2, 3, 4, 5]
  else rankMatrix 1 [2, 3, 4, 5, 6]

def fields (ids : Fin 2 → List String) (ix : Fin 2 → Tensor) :
    Option (Nat × Nat × Nat) :=
  (projectCounts expected sizes ids ix targets ranks).map
    (fun counts => (counts.examples, counts.top1Errors, counts.top5Errors))

example : fields identifiers indices = some (3, 2, 1) := by decide +kernel

/-- The first row of the first batch belongs to global example 2, not 0. -/
example : (projectObservation expected sizes identifiers indices targets ranks).map
    (fun p => (p.rank 0 0, p.rank 1 0, p.rank 2 0)) =
      some ((0 : Fin 6), (1 : Fin 6), (1 : Fin 6)) := by decide +kernel

/-- Duplicate global indices fail even though all target labels agree. -/
example : fields identifiers (fun b =>
    if b = 0 then indices b else integerVector .int64 [1]) = none := by decide +kernel

example : fields identifiers (fun b =>
    if b = 0 then indices b else integerVector .int64 [4]) = none := by decide +kernel

example : fields identifiers (fun b =>
    if b = 0 then indices b else integerVector .int64 []) = none := by decide +kernel

/-- Matching labels cannot repair mismatched independently expected identifiers. -/
example : fields (fun b => if b = 0 then ["e0", "e2"] else identifiers b)
    indices = none := by decide +kernel

example : fields (fun b => if b = 0 then ["e2"] else identifiers b)
    indices = none := by decide +kernel

example : (projectPartition (n := 3) (fun b : Fin 2 => if b = 0 then 3 else 0)
    (fun b => integerVector .int64 (if b = 0 then [1, 2, 3] else []))).isSome =
      false := by decide +kernel

end AdamW.EmpiricalBatches.Checks
