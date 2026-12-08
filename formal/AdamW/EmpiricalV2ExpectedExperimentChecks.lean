import AdamW.EmpiricalV2ExpectedExperiment
import AdamW.EmpiricalV2ExperimentDecodeChecks

/-! Synthetic reference and domain checks; no execution premise is used. -/

namespace AdamW.EmpiricalV2.ExpectedExperimentChecks

open Decode EmpiricalWire ExperimentDecodeChecks DesignDecodeChecks

def syntheticDocument : Ref := ⟨"expected", 0, ExpectedDataDecodeChecks.emptyDigest⟩

def resolve (es : List EmpiricalV2.EvaluationRecord) : Option Expected := do
  let e ← readValidExperimentRecord experimentV
  e.resolveExpected syntheticDocument .synthetic es

theorem resolved_fields : (resolve [ExpectedDataDecodeChecks.baseEvaluation]).map
    (fun e => (e.experiment, e.evaluation, e.evaluationSize, e.trainingSize)) =
    some ("experiment", "eval", 3, 3) ∧
    (resolve [ExpectedDataDecodeChecks.baseEvaluation]).map
    (fun e => (e.trainingBatchSize, e.conditionTrainingExamples, e.conditionBatchSize,
      e.evaluationCrops, e.targets)) = some (2, 3, 2, 1, [1, 6, 3]) := by
  constructor <;> decide +kernel

theorem resolved_geometry : (resolve [ExpectedDataDecodeChecks.baseEvaluation]).map
    (fun e => decide (ExpectedGeometry e)) = some true := by decide +kernel

theorem syntax_to_expected : (readResolvedExpected
    (.array [ExpectedDataDecodeChecks.baseEvaluationV]) experimentV syntheticDocument .synthetic).map
    (fun e => (e.targets, e.trainingSize, decide (ExpectedGeometry e))) =
    some ([1, 6, 3], 3, true) := by decide +kernel

theorem invalid_unrelated_syntax_not_discarded : readResolvedExpected
    (.array [ExpectedDataDecodeChecks.baseEvaluationV, .null]) experimentV syntheticDocument .synthetic =
    none := by decide +kernel

theorem missing_evaluation_rejected : resolve [] = none := by decide +kernel

theorem repeated_identical_evaluation_rejected :
    resolve [ExpectedDataDecodeChecks.baseEvaluation, ExpectedDataDecodeChecks.baseEvaluation] = none := by
  decide +kernel

theorem equal_contents_other_id_not_substituted :
    resolve [{ ExpectedDataDecodeChecks.baseEvaluation with id := "other" }] = none := by decide +kernel

theorem unrelated_evaluation_not_selected : (resolve
    [{ ExpectedDataDecodeChecks.baseEvaluation with id := "other", targets := [1] },
      ExpectedDataDecodeChecks.baseEvaluation]).map Expected.targets = some [1, 6, 3] := by decide +kernel

theorem invalid_targets_not_replaced : resolve
    [{ ExpectedDataDecodeChecks.baseEvaluation with targets := [1, 7, 3] }] = none := by decide +kernel

def domainOf (v : V) : Option (List RunKey × List EntryKey) := do
  let e ← readValidExperimentRecord v
  some (e.runKeys, e.entryKeys)

def oneRun : RunKey := { experiment := "experiment", seed := "seed", rate := 0, decay := 0 }
def oneEntry : EntryKey := ⟨"experiment", "seed", 0, 0, 0⟩

theorem singleton_domain : domainOf experimentV = some ([oneRun], [oneEntry]) := by decide +kernel

def twoCheckpointsV : V := setMember "design"
  (designV [checkpointV "cp" (q "1" "1") "1" "2",
    checkpointV "cp2" (q "2" "1") "2" "4"]
    (conditionsV "1") ["1"] (q "2" "1") finalV "epochs") experimentV

theorem ineligible_checkpoint_in_domain : domainOf twoCheckpointsV =
    some ([oneRun], [oneEntry, ⟨"experiment", "seed", 0, 0, 1⟩]) := by decide +kernel

theorem seed_order_preserved : (domainOf (setMember "seeds"
    (.array [seedV [] "z", seedV [] "a"]) experimentV)).map
    (fun p => p.1.map RunKey.seed) = some ["z", "a"] := by decide +kernel

theorem empty_seed_no_invented_run : domainOf (setMember "seeds" (.array []) experimentV) =
    some ([], []) := by decide +kernel

theorem exact_domain : ExactDomain [oneRun] [oneRun] := by decide +kernel

theorem missing_run_rejected : ¬ ExactDomain [oneRun] [] := by decide +kernel

theorem duplicate_run_rejected : ¬ ExactDomain [oneRun] [oneRun, oneRun] := by decide +kernel

theorem unexpected_run_rejected : ¬ ExactDomain [oneRun]
    [oneRun, { oneRun with rate := 1 }] := by decide +kernel

theorem duplicate_declaration_rejected : ¬ ExactDomain [oneRun, oneRun] [oneRun] := by decide +kernel

theorem domain_does_not_sort_away_multiplicity :
    ExactDomain [oneRun, { oneRun with rate := 1 }]
      [{ oneRun with rate := 1 }, oneRun] ∧
    ¬ ExactDomain [oneRun, { oneRun with rate := 1 }]
      [{ oneRun with rate := 1 }, oneRun, oneRun] := by decide +kernel

end AdamW.EmpiricalV2.ExpectedExperimentChecks
