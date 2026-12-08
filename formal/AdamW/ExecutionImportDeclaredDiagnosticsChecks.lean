import AdamW.ExecutionImportDeclaredDiagnostics
import AdamW.ExecutionImportDeclaredRanksChecks

/-!
# Regressions of declared rank-source diagnostics

The existing one-cell Expected document and the existing Observed documents, supplied as encoded
bytes. Wire decoding is replaced by `decode_encodeDocument`. Each check then evaluates the
record readers and every check of the diagnostic import in the kernel. All records are
synthetic.

Each changed input below is rejected: by `readDeclaredRankSourceE_toOption`,
`readDeclaredRankSource` gives `none` for it. The diagnostic import reports a different first
failure for each:
* another experiment identifier: the projection, with the experiment undeclared;
* another seed identifier: no run with the key;
* segment index 1: the run has one segment;
* the two-rate designation: the rate coordinates, one declared and two designated;
* the Adam method in the base options: method and convention not admitted;
* depth 8 in the base options: the declared conditions;
* an observed `nEpochs` word of 3: the modeled option values, after the declaration and the
  fresh-run checks pass;
* three capture positions: capture selection;
* one capture position: the checkpoint count, one selected and two declared.

The unchanged inputs report no failure.
-/

namespace AdamW.Execution.ImportDeclaredDiagnosticsChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire
open ImportExpectedChecks (designation expectedSyntax)

private theorem except_ok_of_toOption {ε α : Type} (result : Except ε α) (value : α)
    (h : result.toOption = some value) : result = .ok value := by
  cases result with
  | error err => simp [Except.toOption] at h
  | ok found => exact congrArg Except.ok (Option.some.inj h)

def expectedRecord : ExpectedRecord :=
  (readValidExpectedRecord expectedSyntax).get ImportExpectedChecks.expected_is_valid

theorem expected_read :
    readValidExpectedBytesE (encodeDocument expectedSyntax) = .ok expectedRecord := by
  apply except_ok_of_toOption
  rw [readValidExpectedBytesE_toOption, ImportExpectedChecks.expected_bytes]
  exact (Option.some_get _).symm

theorem observed_read :
    readObservedBytesE (encodeDocument ImportObservedChecks.docSyntax) =
      .ok ImportObservedChecks.doc := by
  apply except_ok_of_toOption
  rw [readObservedBytesE_toOption, ImportObservedChecks.decoded_bytes]

def threeEpochRecord : ObservedRecord :=
  { ImportObservedChecks.doc with contexts := [ImportDeclaredRanksChecks.threeEpochContext] }

theorem threeEpoch_read :
    readObservedBytesE (encodeDocument ImportDeclaredRanksChecks.threeEpochSyntax) =
      .ok threeEpochRecord := by
  apply except_ok_of_toOption
  rw [readObservedBytesE_toOption, ImportDeclaredRanksChecks.threeEpoch_bytes]
  decide +kernel

theorem expected_decoded :
    EmpiricalWire.decode (encodeDocument expectedSyntax) = some expectedSyntax :=
  decode_encodeDocument expectedSyntax rfl (by decide +kernel)

theorem observed_decoded :
    EmpiricalWire.decode (encodeDocument ImportObservedChecks.docSyntax) =
      some ImportObservedChecks.docSyntax := by
  obtain ⟨_, _, _, hc, _⟩ :=
    (readObservedRecord_eq_some _ _).mp ImportObservedChecks.decoded_document
  exact decode_encodeDocument _ rfl hc

theorem threeEpoch_decoded :
    EmpiricalWire.decode (encodeDocument ImportDeclaredRanksChecks.threeEpochSyntax) =
      some ImportDeclaredRanksChecks.threeEpochSyntax :=
  decode_encodeDocument _ rfl (by decide +kernel)

/-- The first failure of the rank-source import of the fixture Expected document and the given
Observed document, if there is one. -/
def diagnose {r d : ℕ} (des : ImportDesignation ℤ ℤ Unit 1 ImportSynthetic.expected r d)
    (observedV : V) (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option DeclaredSourceError :=
  errorOf (readDeclaredRankSourceE ImportSynthetic.expected des (encodeDocument expectedSyntax)
    (encodeDocument observedV) key segment positions)

/-- The unchanged inputs report no failure; each changed input reports its failure in the
declaration stage. -/
theorem unchanged :
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      none := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem other_experiment :
    diagnose designation ImportObservedChecks.docSyntax
      { ImportObservedChecks.key with experiment := "other" } 0 [0, 0] =
      some (.declaration (.projection "other" .undeclared)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem other_seed :
    diagnose designation ImportObservedChecks.docSyntax
      { ImportObservedChecks.key with seed := "other" } 0 [0, 0] =
      some (.declaration (.runSegment { ImportObservedChecks.key with seed := "other" } 0
        .runMissing)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem other_segment :
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 1 [0, 0] =
      some (.declaration (.runSegment ImportObservedChecks.key 1 (.segmentMissing 1))) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem extra_rate :
    diagnose ImportSynthetic.designation ImportObservedChecks.docSyntax ImportObservedChecks.key
      0 [0, 0] =
      some (.declaration (.designation "experiment" (.rates 1 2))) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem other_method :
    diagnose { designation with base := { designation.base with algorithm := .adam } }
      ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      some (.declaration (.designation "experiment" .methodNotDeclared)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem other_depth :
    diagnose { designation with base := { designation.base with depth := 8 } }
      ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      some (.declaration (.designation "experiment" .conditions)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem declaration_stage :
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      none ∧
    diagnose designation ImportObservedChecks.docSyntax
      { ImportObservedChecks.key with experiment := "other" } 0 [0, 0] =
      some (.declaration (.projection "other" .undeclared)) ∧
    diagnose designation ImportObservedChecks.docSyntax
      { ImportObservedChecks.key with seed := "other" } 0 [0, 0] =
      some (.declaration (.runSegment { ImportObservedChecks.key with seed := "other" } 0
        .runMissing)) ∧
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 1 [0, 0] =
      some (.declaration (.runSegment ImportObservedChecks.key 1 (.segmentMissing 1))) ∧
    diagnose ImportSynthetic.designation ImportObservedChecks.docSyntax ImportObservedChecks.key
      0 [0, 0] =
      some (.declaration (.designation "experiment" (.rates 1 2))) ∧
    diagnose { designation with base := { designation.base with algorithm := .adam } }
      ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      some (.declaration (.designation "experiment" .methodNotDeclared)) ∧
    diagnose { designation with base := { designation.base with depth := 8 } }
      ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0] =
      some (.declaration (.designation "experiment" .conditions)) :=
  ⟨unchanged, other_experiment, other_seed, other_segment, extra_rate, other_method, other_depth⟩

/-- Changed inputs whose declaration is accepted and whose rank source is rejected. -/
theorem other_option :
    diagnose designation ImportDeclaredRanksChecks.threeEpochSyntax ImportObservedChecks.key 0
      [0, 0] =
      some (.source (.observedOptions ImportObservedChecks.key 0 "context" .modeledOptions)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read threeEpoch_read]
  decide +kernel

theorem extra_capture :
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0, 0] =
      some (.source (.captureSelection ImportObservedChecks.key 0 [0, 0, 0])) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem missing_checkpoint :
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0] =
      some (.source (.checkpointCount ImportObservedChecks.key 0 1 2)) := by
  unfold diagnose
  rw [readDeclaredRankSourceE_of_records _ _ _ _ _ expected_read observed_read]
  decide +kernel

theorem source_stage :
    diagnose designation ImportDeclaredRanksChecks.threeEpochSyntax ImportObservedChecks.key 0
      [0, 0] =
      some (.source (.observedOptions ImportObservedChecks.key 0 "context" .modeledOptions)) ∧
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0, 0, 0] =
      some (.source (.captureSelection ImportObservedChecks.key 0 [0, 0, 0])) ∧
    diagnose designation ImportObservedChecks.docSyntax ImportObservedChecks.key 0 [0] =
      some (.source (.checkpointCount ImportObservedChecks.key 0 1 2)) :=
  ⟨other_option, extra_capture, missing_checkpoint⟩

end AdamW.Execution.ImportDeclaredDiagnosticsChecks
