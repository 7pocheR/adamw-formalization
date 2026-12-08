import AdamW.ExecutionImportDeclaredHistory
import AdamW.ExecutionImportExpectedChecks
import AdamW.ExecutionImportHistoryChecks

/-! Synthetic inputs only. Adding an observed history leaves the predictions
and losses unchanged; an explicitly unknown history cannot pass the stronger
import even when the finite observation remains usable. -/

namespace AdamW.Execution.ImportDeclaredHistoryChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalV2.Chronology EmpiricalWire
open ImportExpectedChecks (designation expectedSyntax)

def represented : List (Nat × Pass) := [
  (0, ImportSynthetic.trainPass "r0-train-1" (.observed .pass_call ImportSynthetic.one) 0
    [ImportSynthetic.trainBatch 0 (.observed .criterion_return ImportSynthetic.eighth)]),
  (0, ImportSynthetic.trainPass "r0-train-2" (.observed .pass_call ImportSynthetic.two) 1
    [ImportSynthetic.trainBatch 1 (.observed .criterion_return ImportSynthetic.lossA)])]

theorem declared_history_epochs :
    (readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.historyDocSyntax) ImportObservedChecks.key 0).map
      (fun d => d.experiment.design.checkpoints.map CheckpointRecord.epoch) = some [1, 2] := by
  simp only [readImportDeclaration, ImportExpectedChecks.expected_bytes,
    ImportObservedChecks.decoded_history_bytes]
  decide +kernel

theorem history_observation :
    (importObservedWithHistory ImportSynthetic.expected designation
      (encodeDocument ImportObservedChecks.historyDocSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0) := by
  have hr : ImportObservedChecks.historyDoc.findRun ImportObservedChecks.key =
      some ImportObservedChecks.historyRun := rfl
  have hc : RunChecks 2 2 ImportObservedChecks.historyRun := by decide +kernel
  have ht : representedTraining ImportObservedChecks.historyDoc ImportObservedChecks.key =
      some represented := by decide +kernel
  have hp : TrainingHistoryChecks ImportObservedChecks.historyRun represented := by decide +kernel
  rw [importObservedWithHistory_of_checks ImportObservedChecks.decoded_history_bytes hr hc ht hp]
  have same : importObserved ImportSynthetic.expected designation
      (encodeDocument ImportObservedChecks.historyDocSyntax) ImportObservedChecks.key 0 [0, 0] =
      importObserved ImportSynthetic.expected designation
        (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0] := by
    unfold importObserved
    rw [ImportObservedChecks.decoded_history_bytes, ImportObservedChecks.decoded_bytes]
    rfl
  rw [same]
  exact ImportExpectedChecks.observed_import

theorem imported_history_observation :
    (importDeclaredWithHistory ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.historyDocSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0) := by
  obtain ⟨declared, hd, hep⟩ := Option.map_eq_some_iff.mp declared_history_epochs
  obtain ⟨out, hh, hout⟩ := Option.map_eq_some_iff.mp history_observation
  have epochs : out.keyed.observation.checkpoints.map Prod.fst =
      declared.experiment.design.checkpoints.map CheckpointRecord.epoch := by
    rw [hout, hep]
    decide +kernel
  have imported := (importDeclared_eq_some _ _ _ _ _ _ _ _).mpr
    ⟨declared, hd, importObservedWithHistory_preserves hh, epochs⟩
  exact Option.map_eq_some_iff.mpr ⟨out,
    (importDeclaredWithHistory_eq_some _ _ _ _ _ _ _ _).mpr ⟨imported, hh⟩, hout⟩

theorem unknown_history_rejected :
    importDeclaredWithHistory ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0] = none := by
  apply importDeclaredWithHistory_none_of_history
  apply importObservedWithHistory_rejects ImportObservedChecks.decoded_bytes
  · rfl
  · decide +kernel

theorem missing_history_does_not_erase_observation :
    (importDeclared ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0) ∧
    importDeclaredWithHistory ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0] = none :=
  ⟨ImportExpectedChecks.imported_observation, unknown_history_rejected⟩

end AdamW.Execution.ImportDeclaredHistoryChecks
