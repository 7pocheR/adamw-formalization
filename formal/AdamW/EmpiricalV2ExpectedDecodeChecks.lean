import AdamW.EmpiricalV2ExpectedDecode
import AdamW.EmpiricalV2QueryDecodeChecks
import AdamW.EmpiricalV2ExpectedExperimentChecks
import AdamW.EmpiricalWireRoundTripDocument

/-! Synthetic complete declarations and deliberately invalid variants.
No check supplies an execution or historical measurement premise. -/

namespace AdamW.EmpiricalV2.ExpectedDecodeChecks

open EmpiricalWire Decode
open QueryDecodeChecks (sideV cellV atV countsV comparisonV coordinateV matchedLossV sliceV
  crossingV normalizationV gridV lossV chronologyV scoreBatchV runKeyV obligationV)
open DesignDecodeChecks (setMember dropMember appendMember duplicateMember swapFirstTwo q)
open ExperimentDecodeChecks (experimentV attachmentsV)
open ExpectedDataDecodeChecks (baseEvaluationV)
open ExpectedExperimentChecks (syntheticDocument)

def declarationV (evaluations experiments queries reports unresolved : List V) : V :=
  .object [
    ("evaluations", .array evaluations), ("experiments", .array experiments),
    ("format", .string "adamw-empirical/2"), ("id", .string "expected"),
    ("kind", .string "expected"), ("purpose", .string "synthetic"),
    ("queries", .array queries), ("reports", .array reports), ("revision", .string "7"),
    ("unresolved", .array unresolved)]

def baseAtV : V := atV (sideV "experiment" "seed") (cellV "0" "0") "0" "0"
def baseV : V := declarationV [baseEvaluationV] [experimentV]
  [countsV "counts" baseAtV]
  [chronologyV "chronology" (runKeyV "experiment" "seed" "0" "0"),
    gridV "grid" "experiment", lossV "loss" baseAtV] []

theorem complete_document_accepted : (readValidExpectedRecord baseV).isSome = true := by
  decide +kernel

theorem metadata_retained :
    (readExpectedRecord baseV).map (fun d => (d.id, d.revision, d.purpose)) =
      some ("expected", 7, .synthetic) := by decide +kernel

theorem collection_ids_retained :
    (readExpectedRecord baseV).map (fun d => (d.evaluations.map EmpiricalV2.EvaluationRecord.id,
      d.experiments.map ExperimentRecord.id)) = some (["eval"], ["experiment"]) ∧
    (readExpectedRecord baseV).map (fun d => (d.queries.map QueryRecord.id,
      d.reports.map ReportRequest.id, d.unresolved)) =
      some (["counts"], ["chronology", "grid", "loss"], []) := by
  constructor <;> decide +kernel

theorem empty_declarations_retained :
    (readValidExpectedRecord (declarationV [] [] [] [] [])).map
      (fun d => (d.evaluations.length, d.experiments.length, d.queries.length)) =
        some (0, 0, 0) := by decide +kernel

theorem literal_version_and_kind :
    readExpectedRecord (setMember "format" (.string "adamw-empirical/1") baseV) = none ∧
    readExpectedRecord (setMember "kind" (.string "observed") baseV) = none := by
  decide +kernel

theorem exact_top_level_members :
    readExpectedRecord (dropMember "unresolved" baseV) = none ∧
    readExpectedRecord (appendMember "zz" .null baseV) = none ∧
    readExpectedRecord (duplicateMember "id" baseV) = none ∧
    readExpectedRecord (swapFirstTwo baseV) = none := by decide +kernel

theorem invalid_unused_evaluation_rejected :
    readValidExpectedRecord (setMember "evaluations" (.array [baseEvaluationV,
      setMember "id" (.string "other") (setMember "targets" (.array [.string "1"])
        baseEvaluationV)]) baseV) = none := by decide +kernel

theorem duplicate_evaluation_not_selected :
    readValidExpectedRecord
      (setMember "evaluations" (.array [baseEvaluationV, baseEvaluationV]) baseV) = none := by
  decide +kernel

theorem duplicate_experiment_retained_before_validity :
    (readExpectedRecord (setMember "experiments" (.array [experimentV, experimentV]) baseV)).map
      (fun d => d.experiments.length) = some 2 ∧
    readValidExpectedRecord (setMember "experiments" (.array [experimentV, experimentV]) baseV) =
      none := by decide +kernel

theorem unknown_evaluation_not_substituted :
    readValidExpectedRecord (setMember "experiments"
      (.array [setMember "evaluation" (.string "other") experimentV]) baseV) = none := by
  decide +kernel

def countsDocument (side cell : V) (checkpoint capture : String) : V :=
  setMember "queries" (.array [countsV "counts" (atV side cell checkpoint capture)]) baseV

theorem invalid_declared_addresses :
    readValidExpectedRecord (countsDocument (sideV "missing" "seed") (cellV "0" "0") "0" "0") =
      none ∧
    readValidExpectedRecord (countsDocument (sideV "experiment" "missing")
      (cellV "0" "0") "0" "0") = none ∧
    readValidExpectedRecord (countsDocument (sideV "experiment" "seed")
      (cellV "1" "0") "0" "0") = none ∧
    readValidExpectedRecord (countsDocument (sideV "experiment" "seed")
      (cellV "0" "1") "0" "0") = none ∧
    readValidExpectedRecord (countsDocument (sideV "experiment" "seed")
      (cellV "0" "0") "1" "0") = none := by decide +kernel

/-- Capture positions and score-batch ranges belong to the Observed domain.
Expected does not manufacture a bound from declared batch geometry. -/
theorem observed_indices_not_bounded_by_expected :
    (readValidExpectedRecord (countsDocument (sideV "experiment" "seed")
      (cellV "0" "0") "0" "999")).isSome = true ∧
    (readValidExpectedRecord (setMember "reports"
      (.array [scoreBatchV "sb" baseAtV "999"]) baseV)).isSome = true := by decide +kernel

theorem unknown_report_reference_rejected :
    readValidExpectedRecord (setMember "reports" (.array [gridV "grid" "missing"]) baseV) = none ∧
    readValidExpectedRecord (setMember "reports"
      (.array [chronologyV "chronology" (runKeyV "experiment" "seed" "1" "0")]) baseV) = none := by
  decide +kernel

theorem query_order_and_multiplicity :
    (readExpectedRecord (setMember "queries"
      (.array [countsV "z" baseAtV, countsV "a" baseAtV]) baseV)).map
        (fun d => d.queries.map QueryRecord.id) = some ["z", "a"] ∧
    readValidExpectedRecord (setMember "queries"
      (.array [countsV "z" baseAtV, countsV "a" baseAtV]) baseV) = none ∧
    readValidExpectedRecord (setMember "queries"
      (.array [countsV "a" baseAtV, countsV "a" baseAtV]) baseV) = none := by decide +kernel

theorem query_and_report_ids_are_separate :
    (readValidExpectedRecord (setMember "reports" (.array [gridV "counts" "experiment"])
      baseV)).isSome = true := by decide +kernel

def queryDocument (request : V) : V := setMember "queries" (.array [request]) baseV

theorem all_single_side_domains :
    (readValidExpectedRecord (queryDocument
      (sliceV "s" "rate" "0" "top1" (sideV "experiment" "seed")))).isSome = true ∧
    (readValidExpectedRecord (queryDocument
      (coordinateV "c" (sideV "experiment" "seed") (cellV "0" "0") ["0"] ["0"] "top1"))).isSome =
      true ∧
    (readValidExpectedRecord (queryDocument
      (crossingV "x" (sideV "experiment" "seed") (cellV "0" "0") "top1" (q "-1" "4")))).isSome =
      true ∧
    (readValidExpectedRecord (queryDocument
      (normalizationV "n" (sideV "experiment" "seed") "0" "391" (q "200" "1")))).isSome =
      true := by decide +kernel

theorem out_of_domain_subsets :
    readValidExpectedRecord (queryDocument
      (sliceV "s" "decay" "1" "top1" (sideV "experiment" "seed"))) = none ∧
    readValidExpectedRecord (queryDocument
      (coordinateV "c" (sideV "experiment" "seed") (cellV "0" "0") ["0", "1"] [] "top1")) = none ∧
    readValidExpectedRecord (queryDocument
      (normalizationV "n" (sideV "experiment" "seed") "1" "391" (q "200" "1"))) = none := by
  decide +kernel

def pairedDocument (evaluations : List V) (left right request : V) : V :=
  declarationV evaluations [setMember "id" (.string "adam") left,
    setMember "id" (.string "adamw") right] [request] [] []

def pairQuery : V :=
  comparisonV "cmp" "sameBudget" (sideV "adam" "seed") (sideV "adamw" "seed") "top1" "top1" "top1"

theorem same_evaluation_accepted :
    (readValidExpectedRecord
      (pairedDocument [baseEvaluationV] experimentV experimentV pairQuery)).isSome = true := by
  decide +kernel

theorem equal_contents_other_evaluation_rejected :
    readValidExpectedRecord (pairedDocument [baseEvaluationV,
      setMember "id" (.string "other") baseEvaluationV] experimentV
        (setMember "evaluation" (.string "other") experimentV) pairQuery) = none := by
  decide +kernel

def emptyLossQuery : V :=
  matchedLossV "m" (sideV "adam" "seed") (sideV "adamw" "seed") [] [] "top1" (q "0" "1")

theorem empty_loss_domain_does_not_waive_attachment :
    readValidExpectedRecord
      (pairedDocument [baseEvaluationV] experimentV experimentV emptyLossQuery) = none ∧
    (readValidExpectedRecord (pairedDocument [baseEvaluationV]
      (attachmentsV ["loss"]) (attachmentsV ["loss"]) emptyLossQuery)).isSome = true := by
  decide +kernel

theorem obligations_retained_and_checked :
    (readExpectedRecord (setMember "unresolved"
      (.array [obligationV "10" "missingData" []]) baseV)).map
        (fun d => d.unresolved.map ObligationRecord.census) = some [10] ∧
    readValidExpectedRecord (setMember "unresolved"
      (.array [obligationV "10" "missingData" []]) baseV) = none := by decide +kernel

def project (v : V) : Option Expected := do
  let d ← readValidExpectedRecord v
  d.project syntheticDocument "experiment"

theorem projection_is_from_declared_records :
    (project baseV).map (fun e => (e.experiment, e.evaluation, e.targets)) =
      some ("experiment", "eval", [1, 6, 3]) ∧
    (project baseV).map (fun e => (e.trainingSize, e.trainingBatchSize, e.evaluationCrops)) =
      some (3, 2, 1) := by constructor <;> decide +kernel

/-- Complete canonical bytes, not a separately supplied syntax object. -/
theorem complete_bytes_accepted :
    (readValidExpectedBytes (encodeDocument baseV)).isSome = true := by
  have hd : EmpiricalWire.decode (encodeDocument baseV) = some baseV :=
    decode_encodeDocument baseV (by rfl) (by decide +kernel)
  simpa only [readValidExpectedBytes, readExpectedBytes, readValidExpectedRecord,
    hd, Option.bind_eq_bind, Option.bind_some] using
    complete_document_accepted

private theorem extraLF_rejected (value : V) :
    readExpectedBytes (encodeDocument value ++ [10]) = none := by
  have he : encodeDocument value ++ [10] = utf8Bytes (encodeValue value ++ ['\n', '\n']) := by
    simp only [encodeDocument, utf8Bytes, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc]
    rfl
  have hu : decodeUTF8 (encodeDocument value ++ [10]) =
      some (encodeValue value ++ ['\n', '\n']) := by
    rw [he]
    exact decodeUTF8_encode _
  have hp : parseDocument (encodeDocument value ++ [10]) = none := by
    simp only [parseDocument, hu, Option.bind_eq_bind, Option.bind_some,
      parseValue_encodeValue_inputFuel]
    rfl
  simp only [readExpectedBytes, EmpiricalWire.decode, hp, Option.bind_eq_bind, Option.bind_none]

theorem noncanonical_bytes_not_repaired :
    readExpectedBytes (encodeDocument baseV ++ [10]) = none := extraLF_rejected baseV

end AdamW.EmpiricalV2.ExpectedDecodeChecks
