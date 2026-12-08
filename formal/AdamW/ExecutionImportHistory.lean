import AdamW.ExecutionImportObserved
import AdamW.EmpiricalV2RunChronology
import AdamW.EmpiricalV2PassChronology

/-!
# Reading observations with their whole-run optimizer-call history

The history check reads the same document and run key as the observation
importer. It examines all process segments, including those not selected for
scientific comparison. A missing history does not invalidate the independent
rank/loss arithmetic, but it prevents this stronger import.

Every supplied training pass of this run is associated with its own segment
history, and repeated identifiers must denote identical records and segments.
Attachment completeness, external artifact resolution, Expected decoding,
full report diagnostics and actual execution are not established here.
The output retains the existing observation and provenance without replacing
counts or measurements by designated values.
-/

namespace AdamW.Execution

open EmpiricalV2.Decode EmpiricalV2.Chronology

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

def importObservedWithHistory (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (bytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option (ImportedRun e.evaluationSize e.classes) := do
  let doc ← readObservedBytes bytes
  let run ← doc.findRun key
  let _ ← projectRun e.trainingSize e.trainingBatchSize run
  let represented ← representedTraining doc key
  if TrainingHistoryChecks run represented then
    importObserved e des bytes key segment positions
  else none

theorem importObservedWithHistory_fields {des : ImportDesignation C σ ρ m e r d}
    {bytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {out : ImportedRun e.evaluationSize e.classes}
    (h : importObservedWithHistory e des bytes key segment positions = some out) :
    ∃ doc run represented,
      readObservedBytes bytes = some doc ∧ doc.findRun key = some run ∧
      RunChecks e.trainingSize e.trainingBatchSize run ∧
      representedTraining doc key = some represented ∧ TrainingHistoryChecks run represented ∧
      importObserved e des bytes key segment positions = some out := by
  unfold importObservedWithHistory at h
  obtain ⟨doc, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨run, hr, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨checked, hc, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨represented, ht, h⟩ := Option.bind_eq_some_iff.mp h
  have hv := checked.property
  rw [projectRun_preserves hc] at hv
  split_ifs at h with valid
  · exact ⟨doc, run, represented, hd, hr, hv, ht, valid, h⟩

theorem importObservedWithHistory_preserves {des : ImportDesignation C σ ρ m e r d}
    {bytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {out : ImportedRun e.evaluationSize e.classes}
    (h : importObservedWithHistory e des bytes key segment positions = some out) :
    importObserved e des bytes key segment positions = some out := by
  obtain ⟨_, _, _, _, _, _, _, _, hi⟩ := importObservedWithHistory_fields h
  exact hi

theorem importObservedWithHistory_of_checks {des : ImportDesignation C σ ρ m e r d}
    {bytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {doc : EmpiricalV2.ObservedRecord} {run : EmpiricalV2.RunRecord}
    {represented : List (ℕ × EmpiricalV2.Pass)}
    (hd : readObservedBytes bytes = some doc) (hr : doc.findRun key = some run)
    (valid : RunChecks e.trainingSize e.trainingBatchSize run)
    (ht : representedTraining doc key = some represented)
    (captured : TrainingHistoryChecks run represented) :
    importObservedWithHistory e des bytes key segment positions =
      importObserved e des bytes key segment positions := by
  simp [importObservedWithHistory, hd, hr, projectRun, valid, ht, captured]

theorem importObservedWithHistory_rejects {des : ImportDesignation C σ ρ m e r d}
    {bytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {doc : EmpiricalV2.ObservedRecord} {run : EmpiricalV2.RunRecord}
    (hd : readObservedBytes bytes = some doc) (hr : doc.findRun key = some run)
    (invalid : ¬ RunChecks e.trainingSize e.trainingBatchSize run) :
    importObservedWithHistory e des bytes key segment positions = none := by
  simp [importObservedWithHistory, hd, hr, projectRun, invalid]

end AdamW.Execution
