import AdamW.ExecutionImportExpected
import AdamW.ExecutionImportHistory

/-!
# A declared observation with its supplied optimizer-call history

The same Observed bytes and run key are used for declaration matching,
observation extraction and whole-run history checking. The result is unchanged:
this function adds acceptance conditions, not new measurements. Histories in
unselected process segments and captured training passes remain subject to the
existing chronology checks.

This is a partial importer for the domain of `importDeclared`. It does not
establish actual execution, native random-generator behavior, artifact-content
resolution, or equality of a declared training budget with completed work.
In particular, matching checkpoint epochs does not by itself verify the declared
checkpoint update counts. Attachment completeness and full format diagnostics
are separate obligations.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode EmpiricalV2.Chronology

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

def importDeclaredWithHistory (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option (ImportedRun e.evaluationSize e.classes) := do
  let _ ← importObservedWithHistory e des observedBytes key segment positions
  importDeclared e des expectedBytes observedBytes key segment positions

/-- Both checks return the same complete record, not merely equal summary
statistics or matching labels. -/
theorem importDeclaredWithHistory_eq_some
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ) (out : ImportedRun e.evaluationSize e.classes) :
    importDeclaredWithHistory e des expectedBytes observedBytes key segment positions = some out ↔
      importDeclared e des expectedBytes observedBytes key segment positions = some out ∧
      importObservedWithHistory e des observedBytes key segment positions = some out := by
  constructor
  · intro h
    obtain ⟨checked, hh, hd⟩ := Option.bind_eq_some_iff.mp h
    have hc := importObservedWithHistory_preserves hh
    have ho := importDeclared_preserves hd
    have same : checked = out := Option.some.inj (hc.symm.trans ho)
    cases same
    exact ⟨hd, hh⟩
  · rintro ⟨hd, hh⟩
    simp [importDeclaredWithHistory, hh, hd]

theorem importDeclaredWithHistory_preserves {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {out : ImportedRun e.evaluationSize e.classes}
    (h : importDeclaredWithHistory e des expectedBytes observedBytes key segment positions =
      some out) :
    importObserved e des observedBytes key segment positions = some out :=
  importDeclared_preserves ((importDeclaredWithHistory_eq_some _ _ _ _ _ _ _ _).mp h).1

/-- The history belongs to the very Observed record retained by declaration
matching. No second independently supplied history record occurs as a premise. -/
theorem importDeclaredWithHistory_fields {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {out : ImportedRun e.evaluationSize e.classes}
    (h : importDeclaredWithHistory e des expectedBytes observedBytes key segment positions =
      some out) :
    ∃ declared run represented,
      ImportDeclarationFields e des expectedBytes observedBytes key segment declared ∧
      out.keyed.observation.checkpoints.map Prod.fst =
        declared.experiment.design.checkpoints.map CheckpointRecord.epoch ∧
      declared.observed.findRun key = some run ∧
      RunChecks e.trainingSize e.trainingBatchSize run ∧
      representedTraining declared.observed key = some represented ∧
      TrainingHistoryChecks run represented ∧
      importObserved e des observedBytes key segment positions = some out := by
  obtain ⟨hd, hh⟩ := (importDeclaredWithHistory_eq_some _ _ _ _ _ _ _ _).mp h
  obtain ⟨declared, hdeclared, ho, epochs⟩ := (importDeclared_eq_some _ _ _ _ _ _ _ _).mp hd
  have fields := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp hdeclared
  obtain ⟨doc, run, represented, hr, hrun, valid, ht, captured, _⟩ :=
    importObservedWithHistory_fields hh
  have same : doc = declared.observed := Option.some.inj (hr.symm.trans fields.2.2.2.1)
  cases same
  exact ⟨declared, run, represented, fields, epochs, hrun, valid, ht, captured, ho⟩

theorem importDeclaredWithHistory_geometry {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {out : ImportedRun e.evaluationSize e.classes}
    (h : importDeclaredWithHistory e des expectedBytes observedBytes key segment positions =
      some out) : ExpectedGeometry e := by
  have hd := ((importDeclaredWithHistory_eq_some _ _ _ _ _ _ _ _).mp h).1
  obtain ⟨declared, hr, _⟩ := (importDeclared_eq_some _ _ _ _ _ _ _ _).mp hd
  exact readImportDeclaration_geometry hr

theorem importDeclaredWithHistory_none_of_history {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ}
    (h : importObservedWithHistory e des observedBytes key segment positions = none) :
    importDeclaredWithHistory e des expectedBytes observedBytes key segment positions = none := by
  simp [importDeclaredWithHistory, h]

theorem importDeclaredWithHistory_none_of_declaration {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ}
    (h : importDeclared e des expectedBytes observedBytes key segment positions = none) :
    importDeclaredWithHistory e des expectedBytes observedBytes key segment positions = none := by
  cases hh : importObservedWithHistory e des observedBytes key segment positions <;>
    simp [importDeclaredWithHistory, hh, h]

end AdamW.Execution
