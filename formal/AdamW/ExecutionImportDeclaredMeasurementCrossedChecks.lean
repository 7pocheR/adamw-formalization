import AdamW.ExecutionImportDeclaredMeasurementSameCellChecks

/-! Synthetic two-seed, two-cell measurement checks. Cell means are computed before the grid
minimum; the mean of the separately minimized runs is a different quantity. -/

namespace AdamW.Execution.ImportDeclaredMeasurementChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire ExperimentComparisons ExperimentDesign
open ImportExpectedChecks (designation experimentSyntax evaluationSyntax)
open DesignDecodeChecks (setMember seedV generatorV)
open ExpectedDecodeChecks (declarationV)
open CoordinateGridChecks (tenthSyntax)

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

/-! ## Two seeds, two cells -/

def crossedExperimentSyntax : V :=
  twoSeedExperimentSyntax [tenthSyntax, ImportDeclaredGridChecks.secondRateSyntax]

def crossedExpectedSyntax : V :=
  declarationV [evaluationSyntax] [crossedExperimentSyntax] [] [] []

/-- Contexts for (rate 0.1, seed 0), (0.2, 0), (0.1, 1) and (0.2, 1). -/
def crossedContexts : List EmpiricalV2.ContextRecord :=
  [ImportObservedChecks.context, ImportDeclaredGridChecks.secondRateContext,
    withSeedOne ImportObservedChecks.context "context2",
    withSeedOne ImportDeclaredGridChecks.secondRateContext "context3"]

def crossedRunSyntaxes : List V :=
  [runFor 0 "seed" "context", runFor 1 "seed" "context1",
    runFor 0 "seed2" "context2", runFor 1 "seed2" "context3"]

/-- Seed 0: three top-1 errors at rate 0.1 and two at rate 0.2; seed 1: the reverse. -/
def crossedEntries : List EmpiricalV2.EntryRecord :=
  [entryFor "seed" 0 "seed-c0" 3, entryFor "seed" 1 "seed-c1" 2,
    entryFor "seed2" 0 "seed2-c0" 2, entryFor "seed2" 1 "seed2-c1" 3]

def crossedObservedSyntax : V :=
  ImportDeclaredGridChecks.observedDocument crossedContexts crossedRunSyntaxes crossedEntries

theorem crossedExpected_bytes :
    readValidExpectedBytes (encodeDocument crossedExpectedSyntax) =
      readValidExpectedRecord crossedExpectedSyntax :=
  ImportDeclaredGridChecks.expectedDocument_bytes crossedExperimentSyntax (by decide +kernel)

theorem crossedObserved_bytes :
    readObservedBytes (encodeDocument crossedObservedSyntax) =
      readObservedRecord crossedObservedSyntax :=
  ImportDeclaredGridChecks.observedDocument_bytes crossedContexts crossedRunSyntaxes
    crossedEntries (by decide +kernel)

def crossedDesignation : ImportDesignation ℤ ℤ Unit 1 ImportSynthetic.expected 2 1 :=
  { ImportSynthetic.designation with seedOf := seedMap }

theorem crossedDesignation_evaluation :
    EmpiricalV2.EvaluationChecks ImportSynthetic.expected
      crossedDesignation.context.input.evaluation :=
  ImportSynthetic.designation_agrees.1

def crossedExperiment : ExperimentRecord :=
  { sameCellExperiment with rates := ImportDeclaredGridChecks.twoCellExperiment.rates }

theorem crossedExperiment_parsed :
    readExperimentRecord crossedExperimentSyntax = some crossedExperiment := by decide +kernel

theorem crossedExperiment_valid : DesignValid crossedExperiment.design := by decide +kernel

def crossedInput (seed : String) : DeclaredGridInput 2 1 :=
  seedInput crossedExpectedSyntax crossedObservedSyntax seed

def crossedDeclaration : ExpectedRecord :=
  { sameCellDeclaration with experiments := [crossedExperiment] }

def crossedDocument : ObservedRecord :=
  { ImportObservedChecks.doc with
    contexts := crossedContexts
    entries := crossedEntries
    runs := [runRecordFor 0 "seed" "context", runRecordFor 1 "seed" "context1",
      runRecordFor 0 "seed2" "context2", runRecordFor 1 "seed2" "context3"] }

theorem crossedExpected_decoded :
    readValidExpectedBytes (encodeDocument crossedExpectedSyntax) = some crossedDeclaration := by
  rw [crossedExpected_bytes]
  decide +kernel

theorem crossedObserved_decoded :
    readObservedBytes (encodeDocument crossedObservedSyntax) = some crossedDocument := by
  rw [crossedObserved_bytes]
  decide +kernel

def crossedContext (second : Bool) (rate : Fin 2) : EmpiricalV2.ContextRecord :=
  if rate = 0 then
    if second then withSeedOne ImportObservedChecks.context "context2"
    else ImportObservedChecks.context
  else
    if second then withSeedOne ImportDeclaredGridChecks.secondRateContext "context3"
    else ImportDeclaredGridChecks.secondRateContext

/-- The same four capture payloads as `crossedEntries`, indexed by seed and rate. -/
def crossedEntry (second : Bool) (rate : Fin 2) : EmpiricalV2.EntryRecord :=
  entryFor (fixtureSeed second) rate.val
    (if second then (if rate = 0 then "seed2-c0" else "seed2-c1")
      else (if rate = 0 then "seed-c0" else "seed-c1"))
    (if second then (if rate = 0 then 2 else 3) else (if rate = 0 then 3 else 2))

def crossedSource (second : Bool) (rate : Fin 2) : DeclaredRankSource :=
  ⟨⟨crossedDeclaration, crossedExperiment, crossedDocument, crossedContext second rate⟩,
    selectedEntry (crossedEntry second rate) (crossedContext second rate).id⟩

theorem crossed_source (second : Bool) (rate : Fin 2) :
    (crossedInput (fixtureSeed second)).source ImportSynthetic.expected crossedDesignation
      crossedExperiment (rate, 0) = some (crossedSource second rate) := by
  apply (readDeclaredRankSource_eq_some ImportSynthetic.expected crossedDesignation
    (encodeDocument crossedExpectedSyntax) (encodeDocument crossedObservedSyntax)
    ((crossedInput (fixtureSeed second)).key crossedExperiment (rate, 0)) 0 [0]
    (crossedSource second rate)).mpr
  refine ⟨?_, ?_, ImportSynthetic.designation_agrees, ?_, ?_⟩
  · cases second <;> fin_cases rate <;>
      simp only [readImportDeclaration, crossedExpected_decoded, crossedObserved_decoded] <;>
      decide +kernel
  · refine ⟨runRecordFor rate.val (fixtureSeed second) (crossedContext second rate).id,
      { ImportObservedChecks.segment with context := (crossedContext second rate).id },
      crossedContext second rate, ?_, ?_, ?_⟩
    all_goals cases second <;> fin_cases rate <;> decide +kernel
  · cases second <;> fin_cases rate <;> rfl
  · rfl

theorem crossed_rank (second : Bool) (rate : Fin 2) :
    assessDeclaredRank ImportSynthetic.expected (crossedSource second rate) 0 =
      .ok (2, ExperimentComparisons.Examples.predictions
        (if second then (if rate = 0 then 2 else 3) else (if rate = 0 then 3 else 2)) 0) := by
  cases second <;> fin_cases rate <;> decide +kernel

theorem crossed_result (second : Bool)
    (i : Fin 2 × Fin 1 × Fin crossedExperiment.design.checkpoints.length) :
    (crossedInput (fixtureSeed second)).result ImportSynthetic.expected crossedDesignation
      crossedExperiment i = .ok (2, ExperimentComparisons.Examples.predictions
        (if second then (if i.1 = 0 then 2 else 3) else (if i.1 = 0 then 3 else 2)) 0) := by
  obtain ⟨rate, decay, checkpoint⟩ := i
  fin_cases decay
  fin_cases checkpoint
  exact (DeclaredGridInput.result_of_source (crossedInput (fixtureSeed second))
    ImportSynthetic.expected crossedDesignation crossedExperiment
    (rate, 0, ⟨0, by decide +kernel⟩) (crossedSource second rate)
    (crossed_source second rate) rfl).trans (crossed_rank second rate)

private theorem crossed_result_seed
    (i : Fin 2 × Fin 1 × Fin crossedExperiment.design.checkpoints.length) :
    (crossedInput "seed").result ImportSynthetic.expected crossedDesignation
      crossedExperiment i = .ok (2, ExperimentComparisons.Examples.predictions
        (if i.1 = 0 then 3 else 2) 0) := by
  simpa only [fixtureSeed, Bool.false_eq_true, ↓reduceIte] using crossed_result false i

private theorem crossed_result_seed2
    (i : Fin 2 × Fin 1 × Fin crossedExperiment.design.checkpoints.length) :
    (crossedInput "seed2").result ImportSynthetic.expected crossedDesignation
      crossedExperiment i = .ok (2, ExperimentComparisons.Examples.predictions
        (if i.1 = 0 then 2 else 3) 0) := by
  simpa only [fixtureSeed, ↓reduceIte] using crossed_result true i

def crossedMeasure (inputs : List (ℕ × DeclaredGridInput 2 1))
    (meaning : MeasurementMeaning) : Option ℚ :=
  readDeclaredMeasurement ImportSynthetic.expected crossedDesignation
    crossedDesignation_evaluation crossedExperiment crossedExperiment_valid inputs meaning

/-- The mean over seeds 0 and 1 over both cells (rates 1/10 and 1/5). -/
def crossedMeaning : MeasurementMeaning :=
  { sameCellMeaning with learningRates := .values [1 / 10, 1 / 5] }

/-- One run over both cells. -/
def crossedSingleMeaning : MeasurementMeaning :=
  { crossedMeaning with seeds := .single }

/-- The cell means are (3/4 + 1/2)/2 = 5/8 at rate 0.1 and (1/2 + 3/4)/2 = 5/8 at rate 0.2. -/
theorem crossed_mean_first :
    crossedMeasure [(10, crossedInput "seed"), (11, crossedInput "seed2")] crossedMeaning =
      some (5 / 8) := by
  simp only [crossedMeasure, readDeclaredMeasurement,
    readDeclaredExperiments, readDeclaredLabelledExperiment, readDeclaredGridExperiment,
    DeclaredGridInput.records, rankRecordsOf, crossed_result_seed, crossed_result_seed2]
  decide +kernel

/-- Each run alone: min(3/4, 1/2) = 1/2 for seed 0 and min(1/2, 3/4) = 1/2 for seed 1. -/
theorem crossed_single_runs :
    crossedMeasure [(10, crossedInput "seed")] crossedSingleMeaning = some (1 / 2) ∧
    crossedMeasure [(11, crossedInput "seed2")] crossedSingleMeaning = some (1 / 2) := by
  simp only [crossedMeasure, readDeclaredMeasurement,
    readDeclaredExperiments, readDeclaredLabelledExperiment, readDeclaredGridExperiment,
    DeclaredGridInput.records, rankRecordsOf, crossed_result_seed, crossed_result_seed2]
  decide +kernel

/-- The mean of the two per-run minima is not the quantity of the two-run collection. -/
theorem mean_before_minimum :
    seedMean [1 / 2, 1 / 2] ≠
      crossedMeasure [(10, crossedInput "seed"), (11, crossedInput "seed2")] crossedMeaning ∧
    crossedMeasure [(10, crossedInput "seed")] crossedSingleMeaning = some (1 / 2) ∧
    crossedMeasure [(11, crossedInput "seed2")] crossedSingleMeaning = some (1 / 2) := by
  refine ⟨?_, crossed_single_runs⟩
  rw [crossed_mean_first]
  decide +kernel

end AdamW.Execution.ImportDeclaredMeasurementChecks
