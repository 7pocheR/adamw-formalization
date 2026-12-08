import AdamW.ExecutionImportDeclaredMeasurementOneCellChecks
import AdamW.ExecutionImportDeclaredGridTwoCellChecks

/-! Synthetic two-seed, one-cell measurement checks: typed document readers, source and rank
checks, retained multiplicity, seed conventions and execution identifiers. -/

namespace AdamW.Execution.ImportDeclaredMeasurementChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire ExperimentComparisons ExperimentDesign
open ImportExpectedChecks (designation experimentSyntax evaluationSyntax)
open DesignDecodeChecks (setMember seedV generatorV)
open ExpectedDecodeChecks (declarationV)
open CoordinateGridChecks (tenthSyntax)

/-! ## Two seeds: documents -/

/-- A second declared seed identifier, with the same generator shape as the fixture seed. -/
def secondSeedV : V := seedV [generatorV "torch" .null] "seed2"

/-- The fixture experiment with the given rate axis, the seeds `seed` and `seed2`, and the
sparse one-checkpoint design (epoch 2, budget 3/2, eligible). -/
def twoSeedExperimentSyntax (rates : List V) : V :=
  setMember "seeds" (.array [DesignDecodeChecks.baseSeedV, secondSeedV])
    (setMember "design" ImportDeclaredRanksChecks.sparseDesign
      (setMember "rates" (.array rates) experimentSyntax))

/-- Designated numeric seeds of the two seed identifiers. The observed-option check requires
the same values in `manualSeed`. -/
def seedMap (s : String) : Option ℕ :=
  if s = "seed" then some 0 else if s = "seed2" then some 1 else none

/-- A context whose observed `manualSeed` word is 1.0, with that seed in its arguments; every
other option is that of `base`. -/
def withSeedOne (base : EmpiricalV2.ContextRecord) (ident : String) :
    EmpiricalV2.ContextRecord :=
  { base with
    id := ident
    argv := base.argv ++ ["-manualSeed", "1"]
    options := base.options.map fun f =>
      if f.name = "manualSeed" then
        { f with observation := .observed .options_after_parse (.number ImportSynthetic.one) }
      else f }

/-- The run with this rate index and seed identifier, with one fresh segment naming
`contextId`. -/
def runFor (rate : ℕ) (seed contextId : String) : V := .object [
  ("key", .object [("decay", writeN 0), ("experiment", .string "experiment"),
    ("rate", writeN rate), ("seed", .string seed)]),
  ("segments", .array [setMember "context" (.string contextId) ImportObservedChecks.segmentSyntax])]

/-- Declared checkpoint 0 of the run with this seed identifier and rate index: one synthetic
epoch-2 capture with pass names from `name`, in which the first `top1` test examples rank
class 1 first. -/
def entryFor (seed : String) (rate : ℕ) (name : String) (top1 : ℕ) : EmpiricalV2.EntryRecord :=
  ⟨⟨"experiment", seed, rate, 0, 0⟩,
    [ImportSynthetic.capture
      (ImportSynthetic.payload name 2 ImportSynthetic.two 1 ImportSynthetic.lossA top1)]⟩

/-- A run input for one seed identifier: segment 0 and capture 0 at the one declared
checkpoint of every cell. -/
def seedInput {r d : ℕ} (expectedV observedV : V) (seed : String) : DeclaredGridInput r d where
  expectedBytes := encodeDocument expectedV
  observedBytes := encodeDocument observedV
  seed := seed
  segment _ := 0
  positions _ := [0]

/-- The two declared seed identifiers, in declaration order. -/
def fixtureSeed (second : Bool) : String := if second then "seed2" else "seed"

/-- The typed run corresponding to `runFor`, including its fresh segment. -/
def runRecordFor (rate : ℕ) (seed contextId : String) : RunRecord :=
  ⟨{ ImportObservedChecks.key with rate := rate, seed := seed },
    [{ ImportObservedChecks.segment with context := contextId }]⟩

/-- Capture zero of a single declared checkpoint, with the enclosing context retained. -/
def selectedEntry (entry : EmpiricalV2.EntryRecord) (contextId : String) : RunCaptures :=
  ⟨"observed", [contextId], 0, entry.key.experiment, entry.key.seed,
    entry.key.rate, entry.key.decay,
    [(0, ⟨"observed", ImportSynthetic.artifact, .synthetic, entry.key,
      [contextId], entry.captures⟩)]⟩

private theorem predictions_ext {a b : RankedPredictions 4 6}
    (h : a.rank = b.rank) : a = b := by
  cases a
  cases b
  cases h
  rfl

private instance : DecidableEq (RankedPredictions 4 6) := fun a b =>
  decidable_of_iff (a.rank = b.rank) ⟨predictions_ext, fun h => congrArg RankedPredictions.rank h⟩

private instance {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α) := fun a b => by
  cases a with
  | error e =>
      cases b with
      | error f => exact decidable_of_iff (e = f) ⟨congrArg Except.error, Except.error.inj⟩
      | ok x => exact isFalse (by intro h; cases h)
  | ok x =>
      cases b with
      | error e => exact isFalse (by intro h; cases h)
      | ok y => exact decidable_of_iff (x = y) ⟨congrArg Except.ok, Except.ok.inj⟩

private instance : DecidableEq (RankImportResult ImportSynthetic.expected.evaluationSize
    ImportSynthetic.expected.classes) :=
  inferInstanceAs (DecidableEq (RankImportResult 4 6))

/-! ## Two seeds, one cell -/

def sameCellExperimentSyntax : V := twoSeedExperimentSyntax [tenthSyntax]

def sameCellExpectedSyntax : V :=
  declarationV [evaluationSyntax] [sameCellExperimentSyntax] [] [] []

def sameCellContexts : List EmpiricalV2.ContextRecord :=
  [ImportObservedChecks.context, withSeedOne ImportObservedChecks.context "context2"]

def sameCellRunSyntaxes : List V := [runFor 0 "seed" "context", runFor 0 "seed2" "context2"]

/-- Equal predictions (three top-1 errors) for both seeds, under distinct pass names. -/
def sameCellEntries : List EmpiricalV2.EntryRecord :=
  [entryFor "seed" 0 "seed-c0" 3, entryFor "seed2" 0 "seed2-c0" 3]

def sameCellObservedSyntax : V :=
  ImportDeclaredGridChecks.observedDocument sameCellContexts sameCellRunSyntaxes sameCellEntries

/-- The `seed2` run's segment names the seed-0 context: its key and the declaration say seed
identifier `seed2`, designated seed 1, while the observed `manualSeed` word is 0. -/
def renamedObservedSyntax : V :=
  ImportDeclaredGridChecks.observedDocument [ImportObservedChecks.context]
    [runFor 0 "seed" "context", runFor 0 "seed2" "context"] sameCellEntries

theorem sameCellExpected_bytes :
    readValidExpectedBytes (encodeDocument sameCellExpectedSyntax) =
      readValidExpectedRecord sameCellExpectedSyntax :=
  ImportDeclaredGridChecks.expectedDocument_bytes sameCellExperimentSyntax (by decide +kernel)

theorem sameCellObserved_bytes :
    readObservedBytes (encodeDocument sameCellObservedSyntax) =
      readObservedRecord sameCellObservedSyntax :=
  ImportDeclaredGridChecks.observedDocument_bytes sameCellContexts sameCellRunSyntaxes
    sameCellEntries (by decide +kernel)

theorem renamedObserved_bytes :
    readObservedBytes (encodeDocument renamedObservedSyntax) =
      readObservedRecord renamedObservedSyntax :=
  ImportDeclaredGridChecks.observedDocument_bytes [ImportObservedChecks.context]
    [runFor 0 "seed" "context", runFor 0 "seed2" "context"] sameCellEntries (by decide +kernel)

def sameCellDesignation : ImportDesignation ℤ ℤ Unit 1 ImportSynthetic.expected 1 1 :=
  { designation with seedOf := seedMap }

theorem sameCellDesignation_evaluation :
    EmpiricalV2.EvaluationChecks ImportSynthetic.expected
      sameCellDesignation.context.input.evaluation :=
  ImportExpectedChecks.designation_agrees.1

def sameCellExperiment : ExperimentRecord :=
  { ImportDeclaredGridChecks.experiment with
    seeds := [DesignDecodeChecks.baseSeed, ⟨"seed2", [⟨"torch", none⟩]⟩]
    design := ⟨.epochs, ⟨2, 1⟩, [⟨"second", ⟨3, 2⟩, 2, 2⟩], [0], .finalEligible,
      ImportDeclaredGridChecks.experiment.design.conditions⟩ }

theorem sameCellExperiment_parsed :
    readExperimentRecord sameCellExperimentSyntax = some sameCellExperiment := by decide +kernel

theorem sameCellExperiment_valid : DesignValid sameCellExperiment.design := by decide +kernel

def sameCellInput (seed : String) : DeclaredGridInput 1 1 :=
  seedInput sameCellExpectedSyntax sameCellObservedSyntax seed

def renamedInput (seed : String) : DeclaredGridInput 1 1 :=
  seedInput sameCellExpectedSyntax renamedObservedSyntax seed

def sameCellDeclaration : ExpectedRecord :=
  { ImportDeclaredGridChecks.declaration with experiments := [sameCellExperiment] }

def sameCellDocument (renamed : Bool) : ObservedRecord :=
  { ImportObservedChecks.doc with
    contexts := if renamed then [ImportObservedChecks.context] else sameCellContexts
    entries := sameCellEntries
    runs := [runRecordFor 0 "seed" "context",
      runRecordFor 0 "seed2" (if renamed then "context" else "context2")] }

theorem sameCellExpected_decoded :
    readValidExpectedBytes (encodeDocument sameCellExpectedSyntax) =
      some sameCellDeclaration := by
  rw [sameCellExpected_bytes]
  decide +kernel

theorem sameCellObserved_decoded :
    readObservedBytes (encodeDocument sameCellObservedSyntax) =
      some (sameCellDocument false) := by
  rw [sameCellObserved_bytes]
  decide +kernel

theorem renamedObserved_decoded :
    readObservedBytes (encodeDocument renamedObservedSyntax) =
      some (sameCellDocument true) := by
  rw [renamedObserved_bytes]
  decide +kernel

def sameCellSource (renamed second : Bool) : DeclaredRankSource :=
  let context := if second && !renamed then
      withSeedOne ImportObservedChecks.context "context2"
    else ImportObservedChecks.context
  ⟨⟨sameCellDeclaration, sameCellExperiment, sameCellDocument renamed, context⟩,
    selectedEntry (entryFor (fixtureSeed second) 0
      (if second then "seed2-c0" else "seed-c0") 3) context.id⟩

theorem sameCell_source (second : Bool) :
    (sameCellInput (fixtureSeed second)).source ImportSynthetic.expected sameCellDesignation
      sameCellExperiment (0, 0) = some (sameCellSource false second) := by
  apply (readDeclaredRankSource_eq_some ImportSynthetic.expected sameCellDesignation
    (encodeDocument sameCellExpectedSyntax) (encodeDocument sameCellObservedSyntax)
    ((sameCellInput (fixtureSeed second)).key sameCellExperiment (0, 0)) 0 [0]
    (sameCellSource false second)).mpr
  refine ⟨?_, ?_, ImportExpectedChecks.designation_agrees, ?_, ?_⟩
  · cases second <;>
      simp only [readImportDeclaration, sameCellExpected_decoded, sameCellObserved_decoded] <;>
      decide +kernel
  · refine ⟨runRecordFor 0 (fixtureSeed second) (if second then "context2" else "context"),
      { ImportObservedChecks.segment with context := if second then "context2" else "context" },
      (if second then withSeedOne ImportObservedChecks.context "context2"
        else ImportObservedChecks.context), ?_, ?_, ?_⟩
    all_goals cases second <;> decide +kernel
  · cases second <;> rfl
  · rfl

theorem renamed_source :
    (renamedInput "seed").source ImportSynthetic.expected sameCellDesignation
      sameCellExperiment (0, 0) = some (sameCellSource true false) := by
  apply (readDeclaredRankSource_eq_some ImportSynthetic.expected sameCellDesignation
    (encodeDocument sameCellExpectedSyntax) (encodeDocument renamedObservedSyntax)
    ((renamedInput "seed").key sameCellExperiment (0, 0)) 0 [0]
    (sameCellSource true false)).mpr
  refine ⟨?_, ?_, ImportExpectedChecks.designation_agrees, ?_, ?_⟩
  · simp only [readImportDeclaration, renamedInput, seedInput,
      sameCellExpected_decoded, renamedObserved_decoded]
    decide +kernel
  · refine ⟨runRecordFor 0 "seed" "context", ImportObservedChecks.segment,
      ImportObservedChecks.context, ?_, ?_, ?_⟩ <;> decide +kernel
  · rfl
  · rfl

theorem renamed_source_rejected :
    (renamedInput "seed2").source ImportSynthetic.expected sameCellDesignation
      sameCellExperiment (0, 0) = none := by
  apply Option.isNone_iff_eq_none.mp
  simp only [DeclaredGridInput.source, renamedInput, seedInput, readDeclaredRankSource,
    readImportDeclaration, sameCellExpected_decoded, renamedObserved_decoded]
  decide +kernel

theorem sameCell_rank (renamed second : Bool) :
    assessDeclaredRank ImportSynthetic.expected (sameCellSource renamed second) 0 =
      .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by
  cases renamed <;> cases second <;> decide +kernel

theorem sameCell_result (second : Bool)
    (i : Fin 1 × Fin 1 × Fin sameCellExperiment.design.checkpoints.length) :
    (sameCellInput (fixtureSeed second)).result ImportSynthetic.expected sameCellDesignation
      sameCellExperiment i = .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by
  obtain ⟨rate, decay, checkpoint⟩ := i
  fin_cases rate
  fin_cases decay
  fin_cases checkpoint
  exact (DeclaredGridInput.result_of_source (sameCellInput (fixtureSeed second))
    ImportSynthetic.expected sameCellDesignation sameCellExperiment
    (0, 0, ⟨0, by decide +kernel⟩) (sameCellSource false second)
    (sameCell_source second) rfl).trans (sameCell_rank false second)

private theorem sameCell_result_seed
    (i : Fin 1 × Fin 1 × Fin sameCellExperiment.design.checkpoints.length) :
    (sameCellInput "seed").result ImportSynthetic.expected sameCellDesignation
      sameCellExperiment i = .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by
  simpa only [fixtureSeed, Bool.false_eq_true, ↓reduceIte] using sameCell_result false i

private theorem sameCell_result_seed2
    (i : Fin 1 × Fin 1 × Fin sameCellExperiment.design.checkpoints.length) :
    (sameCellInput "seed2").result ImportSynthetic.expected sameCellDesignation
      sameCellExperiment i = .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by
  simpa only [fixtureSeed, ↓reduceIte] using sameCell_result true i

theorem renamed_result
    (i : Fin 1 × Fin 1 × Fin sameCellExperiment.design.checkpoints.length) :
    (renamedInput "seed").result ImportSynthetic.expected sameCellDesignation
      sameCellExperiment i = .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by
  obtain ⟨rate, decay, checkpoint⟩ := i
  fin_cases rate
  fin_cases decay
  fin_cases checkpoint
  exact (DeclaredGridInput.result_of_source (renamedInput "seed")
    ImportSynthetic.expected sameCellDesignation sameCellExperiment
    (0, 0, ⟨0, by decide +kernel⟩) (sameCellSource true false)
    renamed_source rfl).trans (sameCell_rank true false)

theorem renamed_import_rejected :
    readDeclaredGridExperiment ImportSynthetic.expected sameCellDesignation
      sameCellDesignation_evaluation sameCellExperiment sameCellExperiment_valid
      (renamedInput "seed2") = none := by
  apply readDeclaredGridExperiment_none_of_error ImportSynthetic.expected sameCellDesignation
    sameCellDesignation_evaluation sameCellExperiment sameCellExperiment_valid (renamedInput "seed2")
    (0, 0, ⟨0, by decide +kernel⟩) .wrongRunIdentity
  exact DeclaredGridInput.result_of_none (renamedInput "seed2")
    ImportSynthetic.expected sameCellDesignation sameCellExperiment
    (0, 0, ⟨0, by decide +kernel⟩) renamed_source_rejected

def sameCellRuns (inputs : List (ℕ × DeclaredGridInput 1 1)) :=
  readDeclaredExperiments ImportSynthetic.expected sameCellDesignation
    sameCellDesignation_evaluation sameCellExperiment sameCellExperiment_valid inputs

def sameCellMeasure (inputs : List (ℕ × DeclaredGridInput 1 1))
    (meaning : MeasurementMeaning) : Option ℚ :=
  readDeclaredMeasurement ImportSynthetic.expected sameCellDesignation
    sameCellDesignation_evaluation sameCellExperiment sameCellExperiment_valid inputs meaning

/-- The mean over seeds 0 and 1 of the top-1 rate at the one sparse checkpoint. -/
def sameCellMeaning : MeasurementMeaning :=
  { oneCellMeaning with plan := sparsePlan, seeds := .mean [0, 1] }

/-- Execution identifiers 10 and 11 with seeds 0 and 1 are both retained, in order, and their
prediction tables are equal. -/
theorem same_cell_retained :
    (sameCellRuns [(10, sameCellInput "seed"), (11, sameCellInput "seed2")]).map
      (fun runs => (runs.map Prod.fst, equalTables runs)) = some ([⟨10, 0⟩, ⟨11, 1⟩], true) := by
  simp only [sameCellRuns, readDeclaredExperiments,
    readDeclaredLabelledExperiment, readDeclaredGridExperiment, DeclaredGridInput.records,
    rankRecordsOf, sameCell_result_seed, sameCell_result_seed2]
  decide +kernel

/-- The mean over the two retained runs, both with rate 3/4, is 3/4. -/
theorem same_cell_mean :
    sameCellMeasure [(10, sameCellInput "seed"), (11, sameCellInput "seed2")] sameCellMeaning =
      some (3 / 4) := by
  simp only [sameCellMeasure, readDeclaredMeasurement,
    readDeclaredExperiments, readDeclaredLabelledExperiment, readDeclaredGridExperiment,
    DeclaredGridInput.records, rankRecordsOf, sameCell_result_seed, sameCell_result_seed2]
  decide +kernel

/-- Identifier 10 reused for seeds 0 and 1: both runs are imported, and the quantity's
distinct-identifier check rejects the collection, whose seeds fit `mean [0, 1]`. -/
theorem reused_identifier_rejected :
    (sameCellRuns [(10, sameCellInput "seed"), (10, sameCellInput "seed2")]).map
      (fun runs => runs.map Prod.fst) = some [⟨10, 0⟩, ⟨10, 1⟩] ∧
    sameCellMeasure [(10, sameCellInput "seed"), (10, sameCellInput "seed2")] sameCellMeaning =
      none := by
  simp only [sameCellRuns, sameCellMeasure, readDeclaredMeasurement,
    readDeclaredExperiments, readDeclaredLabelledExperiment, readDeclaredGridExperiment,
    DeclaredGridInput.records, rankRecordsOf, sameCell_result_seed, sameCell_result_seed2]
  decide +kernel

/-- The seed-0 run under identifiers 10 and 11 is imported twice and rejected by the `unstated`
convention, which requires distinct seeds. -/
theorem repeated_seed_rejected :
    (sameCellRuns [(10, sameCellInput "seed"), (11, sameCellInput "seed")]).map
      (fun runs => runs.map Prod.fst) = some [⟨10, 0⟩, ⟨11, 0⟩] ∧
    sameCellMeasure [(10, sameCellInput "seed"), (11, sameCellInput "seed")]
      { sameCellMeaning with seeds := .unstated } = none := by
  simp only [sameCellRuns, sameCellMeasure, readDeclaredMeasurement,
    readDeclaredExperiments, readDeclaredLabelledExperiment, readDeclaredGridExperiment,
    DeclaredGridInput.records, rankRecordsOf, sameCell_result_seed]
  decide +kernel

/-- In the document where the `seed2` run names the seed-0 context, the seed-0 run is imported
and the `seed2` run is rejected: designated seed 1 is not the observed `manualSeed` value 0. -/
theorem seed_option_checked :
    (sameCellRuns [(10, renamedInput "seed")]).map (fun runs => runs.map Prod.fst) =
      some [⟨10, 0⟩] ∧
    (sameCellRuns [(11, renamedInput "seed2")]).isNone = true := by
  constructor
  · simp only [sameCellRuns, readDeclaredExperiments, readDeclaredLabelledExperiment,
      readDeclaredGridExperiment, DeclaredGridInput.records, rankRecordsOf, renamed_result]
    decide +kernel
  · simp [sameCellRuns, readDeclaredExperiments, readDeclaredLabelledExperiment,
      renamed_import_rejected]

end AdamW.Execution.ImportDeclaredMeasurementChecks
