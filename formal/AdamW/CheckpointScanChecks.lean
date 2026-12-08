import AdamW.CheckpointScan
import AdamW.MetricArithmetic

/-! Synthetic strict-selection and ordered numerical examples. These are not
observations of a historical run or native Lua/Torch execution. -/

namespace AdamW.CheckpointScan.Checks

open MetricArithmetic

theorem strict_update_and_paired_tie :
    run (fun pair : Rat × Rat => pair.1) [(3, 10), (2, 9), (2, 1)] = some (2, 9) := by
  decide +kernel

theorem resumed_suffix :
    run (fun pair : Rat × Rat => pair.1) [(4, 5), (3, 7)] = some (3, 7) := by
  decide +kernel

theorem empty_has_no_finite_endpoint : run (id : Rat → Rat) [] = none := rfl

def firstCounts : List BatchInput :=
  [⟨128, 127, by decide, by decide⟩, ⟨80, 80, by decide, by decide⟩]

def laterCounts : List BatchInput :=
  [⟨128, 128, by decide, by decide⟩, ⟨80, 79, by decide, by decide⟩]

/-- Capture the model's original ordered nodes, including adjacent states. -/
def modelWords (state : State) : List BatchInput → List StepWords
  | [] => []
  | input :: rest =>
      let next := advance state input
      ⟨state, replayBatch input.correct input.examples, next⟩ :: modelWords next rest

def capturedResult (counts : List BatchInput) : Option Result :=
  checkMetric counts (modelWords initial counts) (replayFinal counts)

def firstResult : Option Result := capturedResult firstCounts
def laterResult : Option Result := capturedResult laterCounts

theorem both_traces_accepted : firstResult.isSome = true ∧ laterResult.isSome = true := by
  decide +kernel

theorem same_exact_error :
    firstResult.map Result.exact = some (100 / 208 : Rat) ∧
    laterResult.map Result.exact = some (100 / 208 : Rat) := by
  decide +kernel

/-- The only error moves between original batch sizes 128 and 80. The full
epoch values differ although the original counts and exact percentages tie. -/
theorem modeled_strict_difference :
    (do let earlier ← firstResult
        let later ← laterResult
        pure (decide (later.value < earlier.value))) = some true := by
  decide +kernel

def selectedBy (score : Result → Rat) : Option Nat := do
  let earlier ← firstResult
  let later ← laterResult
  let selected ← run (fun pair : Nat × Result => score pair.2) [(0, earlier), (1, later)]
  pure selected.1

theorem rounded_selection_is_later : selectedBy Result.value = some 1 := by decide +kernel
theorem exact_selection_is_earlier : selectedBy Result.exact = some 0 := by decide +kernel

theorem order_guard_rejects_split_tie :
    (do let earlier ← firstResult
        let later ← laterResult
        pure (checkOrder (Finset.univ : Finset (Fin 2))
          (fun i => if i.val = 0 then earlier.value else later.value)
          (fun i => if i.val = 0 then earlier.exact else later.exact))) = some false := by
  decide +kernel

end AdamW.CheckpointScan.Checks
