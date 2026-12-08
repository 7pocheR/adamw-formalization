import AdamW.ExecutionImportExpected
import AdamW.ExecutionImportObservedChecks
import AdamW.EmpiricalV2ExpectedDecodeChecks
import AdamW.Lua.SourceLiteralExpansion

/-! A complete synthetic one-cell declaration and the existing two-epoch
observation. The references are fixture identifiers, not authenticated artifacts.
The imported numbers are synthetic and are never paper measurements. -/

namespace AdamW.Execution.ImportExpectedChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire
open DesignDecodeChecks (q checkpointV designV finalV setMember)
open ExpectedDataDecodeChecks (artifactV evaluationV trainingV)
open ExpectedDecodeChecks (declarationV)
open CoordinateGridChecks (tenthSyntax)

def grid : ExperimentComparisons.ParameterGrid 1 1 where
  learningRate _ := 1 / 10
  decay _ := 1 / 10
  learningRate_unique := fun _ _ _ => Subsingleton.elim _ _
  decay_unique := fun _ _ _ => Subsingleton.elim _ _

def loading : GridLoading grid where
  rate _ := ⟨⟨"0.1"⟩, Coordinates.tenthWord,
    3602879701896397 / 36028797018963968,
    Coordinates.tenth_corresponds, Coordinates.tenthWord_value⟩
  decay _ := ⟨⟨"0.1"⟩, Coordinates.tenthWord,
    3602879701896397 / 36028797018963968,
    Coordinates.tenth_corresponds, Coordinates.tenthWord_value⟩

def designation : ImportDesignation ℤ ℤ Unit 1 ImportSynthetic.expected 1 1 where
  context := ImportSynthetic.importContext
  base := Synthetic.adamwBase
  grid := grid
  loading := loading
  seedOf := ImportSynthetic.designation.seedOf

def conditionsSyntax : V := .object [
  ("backwardShake", .boolean true), ("batchSize", .string "2"), ("depth", .string "26"),
  ("evaluationCrops", .string "1"), ("firstBlockWidth", .string "64"),
  ("forwardShake", .boolean true), ("residualBranches", .string "2"),
  ("schedule", .object [("kind", .string "fixed")]), ("shakeImage", .boolean true),
  ("trainingExamples", .string "2")]

def designSyntax : V := designV
  [checkpointV "first" (q "1" "1") "1" "1", checkpointV "second" (q "2" "1") "2" "2"]
  conditionsSyntax ["0", "1"] (q "2" "1") finalV "epochs"

def experimentSyntax : V := .object [
  ("attachments", .array [.string "loss"]), ("convention", .string "normalizedDecay"),
  ("decays", .array [tenthSyntax]), ("design", designSyntax),
  ("evaluation", .string "evaluation"), ("expectedOptions", .array []),
  ("id", .string "experiment"), ("method", .string "adamw"),
  ("rates", .array [tenthSyntax]), ("seeds", .array [DesignDecodeChecks.baseSeedV]),
  ("training", trainingV "2" artifactV artifactV "2")]

def evaluationSyntax : V :=
  evaluationV "6" artifactV "evaluation" artifactV "4" "val" ["1", "1", "1", "1"]

def expectedSyntax : V := declarationV [evaluationSyntax] [experimentSyntax] [] [] []

theorem expected_is_valid : (readValidExpectedRecord expectedSyntax).isSome = true := by
  decide +kernel

theorem invalid_split_rejected :
    readValidExpectedRecord (setMember "evaluations"
      (.array [setMember "split" (.string "test") evaluationSyntax]) expectedSyntax) = none := by
  decide +kernel

theorem expected_bytes : readValidExpectedBytes (encodeDocument expectedSyntax) =
    readValidExpectedRecord expectedSyntax := by
  simp only [readValidExpectedBytes, readExpectedBytes, readValidExpectedRecord,
    decode_encodeDocument expectedSyntax (by rfl) (by decide +kernel),
    Option.bind_eq_bind, Option.bind_some]

/-- The existing observation has precisely one run and two entries, exactly
the declared domain. The output records which checkpoint epochs were read. -/
theorem declaration_epochs :
    (readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0).map
      (fun d => d.experiment.design.checkpoints.map CheckpointRecord.epoch) = some [1, 2] := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem designation_agrees : designation.Agrees := by decide +kernel

theorem observed_options :
    observedOptionsAgree designation ImportObservedChecks.key ImportObservedChecks.context = true := by
  decide +kernel

theorem observed_import :
    (importObserved ImportSynthetic.expected designation (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 [0, 0]).map (fun out => out.keyed.observation) =
        some (ImportSynthetic.executed 0) := by
  have hc : ImportObservedChecks.doc.segmentContext ImportObservedChecks.key 0 =
      some (ImportObservedChecks.run, ImportObservedChecks.segment, ImportObservedChecks.context) := by
    decide +kernel
  have hf : observedFreshChecks ImportObservedChecks.doc ImportSynthetic.expected 0
      ImportObservedChecks.segment ImportObservedChecks.context := by decide +kernel
  have hi : importRun ImportSynthetic.expected ImportSynthetic.run₀ =
      some (ImportSynthetic.executed 0) := ImportSynthetic.run₀_output
  have ha : ImportSynthetic.run₀.rate < 1 := by decide
  have hb : ImportSynthetic.run₀.decay < 1 := by decide
  have hs : designation.seedOf ImportSynthetic.run₀.seed = some 0 := rfl
  unfold importObserved
  rw [ImportObservedChecks.decoded_bytes]
  simp only [Option.bind_eq_bind, Option.bind_some, hc]
  rw [if_pos ⟨hf, observed_options⟩, ImportObservedChecks.selected_entries]
  simp only [Option.bind_some]
  unfold importKeyed
  rw [if_pos designation_agrees, dif_pos ha, dif_pos hb, hs, hi]
  dsimp only
  rfl

/-- Actual bytes of both documents reach the unchanged downstream observation. -/
theorem imported_observation :
    (importDeclared ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0]).map
      (fun out => out.keyed.observation) = some (ImportSynthetic.executed 0) := by
  obtain ⟨declared, hd, hep⟩ := Option.map_eq_some_iff.mp declaration_epochs
  obtain ⟨out, ho, hout⟩ := Option.map_eq_some_iff.mp observed_import
  have epochs : out.keyed.observation.checkpoints.map Prod.fst =
      declared.experiment.design.checkpoints.map CheckpointRecord.epoch := by
    rw [hout, hep]
    decide +kernel
  exact Option.map_eq_some_iff.mpr ⟨out,
    (importDeclared_eq_some _ _ _ _ _ _ _ _).mpr ⟨declared, hd, ho, epochs⟩, hout⟩

/-- An extra cell in the execution designation cannot be silently ignored when
the document declares a smaller parameter grid. -/
theorem extra_designated_cell_rejected :
    readImportDeclaration ImportSynthetic.expected ImportSynthetic.designation
      (encodeDocument expectedSyntax) (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 = none := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem wrong_seed_not_substituted :
    readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax)
      {ImportObservedChecks.key with seed := "other"} 0 = none := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem wrong_segment_not_substituted :
    readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 1 = none := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem wrong_method_not_substituted :
    readImportDeclaration ImportSynthetic.expected
      {designation with base := {designation.base with algorithm := .adam}}
      (encodeDocument expectedSyntax) (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 = none := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem changed_conditions_rejected :
    readImportDeclaration ImportSynthetic.expected
      {designation with base := {designation.base with depth := 8}}
      (encodeDocument expectedSyntax) (encodeDocument ImportObservedChecks.docSyntax)
      ImportObservedChecks.key 0 = none := by
  simp only [readImportDeclaration, expected_bytes, ImportObservedChecks.decoded_bytes]
  decide +kernel

end AdamW.Execution.ImportExpectedChecks
