import AdamW.ExecutionImportHistory
import AdamW.ExecutionImportObservedChecks

namespace AdamW.Execution.ImportObservedChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalV2.Chronology EmpiricalWire

/-- The old example has enough data for its finite observation arithmetic,
but its explicitly unknown segment history cannot support chronology. -/
theorem observation_without_history_rejected :
    importObservedWithHistory ImportSynthetic.expected ImportSynthetic.designation
      (EmpiricalWire.encodeDocument docSyntax) key 0 [0, 0] = none := by
  apply importObservedWithHistory_rejects decoded_bytes
  · rfl
  · decide +kernel

def suppliedHistory : UpdateHistory :=
  ⟨[⟨0, 0, "r0-train-1"⟩, ⟨0, 1, "r0-train-2"⟩],
    [⟨2, [0], true, "r0-train-1", 2, 0⟩, ⟨2, [0], true, "r0-train-2", 2, 1⟩]⟩

def historySegment : SegmentRecord :=
  {segment with
    history := .observed .wrapper_update suppliedHistory,
    nextUpdate := .observed .wrapper_update 2}
def historyRun : RunRecord := {run with segments := [historySegment]}
def historyDoc : ObservedRecord := {doc with runs := [historyRun]}

def historyPassSyntax (p : HistoryPass) : V := .object [
  ("batchSize", writeN p.batchSize), ("consumption", .array (p.consumption.map writeN)),
  ("ended", .boolean p.ended), ("id", .string p.id), ("size", writeN p.size),
  ("updateStart", writeN p.updateStart)]

def suppliedHistorySyntax : V := .object [
  ("calls", .array (suppliedHistory.calls.map fun c => .object [
    ("enqueue", writeN c.enqueue), ("ordinal", writeN c.ordinal), ("pass", .string c.pass)])),
  ("passes", .array (suppliedHistory.passes.map historyPassSyntax))]

def historySegmentSyntax : V := .object [
  ("context", .string "context"), ("firstUpdate", observedV .wrapper_update (writeN 0)),
  ("history", observedV .wrapper_update suppliedHistorySyntax),
  ("nextUpdate", observedV .wrapper_update (writeN 2)), ("ordinal", writeN 0),
  ("restore", reasonV "notApplicable" "freshSegment"),
  ("start", .object [("kind", .string "fresh")]),
  ("supervisor", reasonV "unknown" "legacyUnavailable")]

def historyRunSyntax : V := .object [
  ("key", .object [("decay", writeN 0), ("experiment", .string "experiment"),
    ("rate", writeN 0), ("seed", .string "seed")]),
  ("segments", .array [historySegmentSyntax])]

def historyDocSyntax : V := .object [
  ("contexts", .array [writeContextRecord context]), ("entries", .array (entries.map entrySyntax)),
  ("expected", writeRef ImportSynthetic.artifact), ("format", .string "adamw-empirical/2"),
  ("id", .string "observed"), ("kind", .string "observed"),
  ("purpose", .string "synthetic"), ("runs", .array [historyRunSyntax])]

theorem decoded_history_document : readObservedRecord historyDocSyntax = some historyDoc := by
  decide +kernel

theorem decoded_history_bytes : readObservedBytes (encodeDocument historyDocSyntax) =
    some historyDoc := by
  obtain ⟨members, hv, hk, hc, _⟩ :=
    (readObservedRecord_eq_some historyDocSyntax historyDoc).mp decoded_history_document
  have hs : documentShape historyDocSyntax = true := rfl
  simp [readObservedBytes, decode_encodeDocument historyDocSyntax hs hc, decoded_history_document]

/-- Explicit records for both optimizer invocations support the stronger
import, while the predictions and losses are exactly the earlier example's. -/
theorem imported_history_observation :
    (importObservedWithHistory ImportSynthetic.expected ImportSynthetic.designation
      (encodeDocument historyDocSyntax) key 0 [0, 0]).map (fun out => out.keyed.observation) =
      some (ImportSynthetic.executed 0) := by
  have hr : historyDoc.findRun key = some historyRun := rfl
  have hc : RunChecks 2 2 historyRun := by decide +kernel
  let represented : List (Nat × Pass) := [
    (0, ImportSynthetic.trainPass "r0-train-1" (.observed .pass_call ImportSynthetic.one) 0
      [ImportSynthetic.trainBatch 0 (.observed .criterion_return ImportSynthetic.eighth)]),
    (0, ImportSynthetic.trainPass "r0-train-2" (.observed .pass_call ImportSynthetic.two) 1
      [ImportSynthetic.trainBatch 1 (.observed .criterion_return ImportSynthetic.lossA)])]
  have ht : representedTraining historyDoc key = some represented := by decide +kernel
  have hp : TrainingHistoryChecks historyRun represented := by decide +kernel
  rw [importObservedWithHistory_of_checks decoded_history_bytes hr hc ht hp]
  have same : importObserved ImportSynthetic.expected ImportSynthetic.designation
      (encodeDocument historyDocSyntax) key 0 [0, 0] =
      importObserved ImportSynthetic.expected ImportSynthetic.designation
        (encodeDocument docSyntax) key 0 [0, 0] := by
    unfold importObserved
    rw [decoded_history_bytes, decoded_bytes]
    rfl
  rw [same]
  exact imported_observation

end AdamW.Execution.ImportObservedChecks
