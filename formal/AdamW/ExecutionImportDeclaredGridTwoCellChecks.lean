import AdamW.ExecutionImportDeclaredGridOneCellChecks

/-! Synthetic two-cell byte-input checks. The rate coordinates are 0.1 and 0.2 with decay
0.1. Each run has its own context and captures. Final top-1 rates are 3/4 and 1/2; top-5 rates
both equal zero. Failed non-winning cells prevent comparison, and swapped contexts are rejected.
These fixtures establish no historical execution. -/

namespace AdamW.Execution.ImportDeclaredGridChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire ExperimentDesign
open ImportExpectedChecks (designation expectedSyntax experimentSyntax evaluationSyntax)
open DesignDecodeChecks (setMember)
open ExpectedDecodeChecks (declarationV)
open CoordinateDecodeChecks (fraction coordinateSyntax)
open CoordinateGridChecks (tenthSyntax)

/-! ## Two cells: declaration -/

/-- The second learning-rate coordinate, written from the synthetic loading of rate index 1:
nominal 1/5, its supplied token and its loaded binary64 word. -/
def secondRateSyntax : V :=
  coordinateSyntax (fraction "1" "5") (ImportSynthetic.coordinateLoading.rate 1).token.text
    "exact" (ImportSynthetic.coordinateLoading.rate 1).word

/-- The fixture experiment with the rate axis 0.1, 0.2; every other member is unchanged. -/
def twoCellExperimentSyntax : V :=
  setMember "rates" (.array [tenthSyntax, secondRateSyntax]) experimentSyntax

def twoCellExpectedSyntax : V :=
  declarationV [evaluationSyntax] [twoCellExperimentSyntax] [] [] []

theorem expectedDocument_bytes (experimentV : V)
    (hc : canonical (declarationV [evaluationSyntax] [experimentV] [] [] []) = true) :
    readValidExpectedBytes (encodeDocument (declarationV [evaluationSyntax] [experimentV] [] [] [])) =
      readValidExpectedRecord (declarationV [evaluationSyntax] [experimentV] [] [] []) := by
  simp only [readValidExpectedBytes, readExpectedBytes, readValidExpectedRecord,
    decode_encodeDocument (declarationV [evaluationSyntax] [experimentV] [] [] []) rfl hc,
    Option.bind_eq_bind, Option.bind_some]

theorem twoCellExpected_bytes :
    readValidExpectedBytes (encodeDocument twoCellExpectedSyntax) =
      readValidExpectedRecord twoCellExpectedSyntax :=
  expectedDocument_bytes twoCellExperimentSyntax (by decide +kernel)

abbrev twoCellExperiment : ExperimentRecord :=
  { (readExperimentRecord twoCellExperimentSyntax).get (by decide +kernel) with
    id := "experiment", method := .adamw, convention := .normalizedDecay,
    design := experiment.design }

theorem twoCellExperiment_parsed :
    readExperimentRecord twoCellExperimentSyntax = some twoCellExperiment := by decide +kernel

theorem twoCellExperiment_valid : DesignValid twoCellExperiment.design := by decide +kernel

def twoCellFirstCheckpoint : Fin twoCellExperiment.design.checkpoints.length :=
  ⟨0, by decide +kernel⟩

/-- The decoded two-cell experiment agrees with the two-rate synthetic designation: nominal
values, tokens and loaded words of both rates and of the decay, method, convention and
conditions. -/
theorem twoCell_declaration_agrees :
    ImportSynthetic.designation.DeclarationAgrees twoCellExperiment ∧
    twoCellExperiment.rates.map declaredCoordinateIdentity =
      [(1 / 10, "0.1", 0x3fb999999999999a), (1 / 5, "0.2", 0x3fc999999999999a)] := by
  decide +kernel

/-! ## Two cells: observation -/

/-- The context of rate index 1: the fixture context with the `LR` field holding the loaded word
of rate index 1 and that rate's token in the arguments. -/
def secondRateContext : EmpiricalV2.ContextRecord :=
  { ImportObservedChecks.context with
    id := "context1"
    argv := ["-LR", (ImportSynthetic.coordinateLoading.rate 1).token.text, "-weightDecay", "0.1"]
    options := ImportObservedChecks.context.options.map fun f =>
      if f.name = "LR" then
        { f with observation :=
            .observed .options_after_parse (.number (ImportSynthetic.coordinateLoading.rate 1).word) }
      else f }

/-- The fixture run's syntax at a rate index, with its one fresh segment naming `contextId`. -/
def runSyntaxAt (rate : ℕ) (contextId : String) : V := .object [
  ("key", .object [("decay", writeN 0), ("experiment", .string "experiment"),
    ("rate", writeN rate), ("seed", .string "seed")]),
  ("segments", .array [setMember "context" (.string contextId) ImportObservedChecks.segmentSyntax])]

/-- At rate index 0 with the fixture context, the builder gives the existing run syntax. -/
theorem runSyntaxAt_fixture : runSyntaxAt 0 "context" = ImportObservedChecks.runSyntax := by
  decide +kernel

/-- The r0 entries at rate index 0 and the r1 entries at rate index 1, both checkpoints each. -/
def twoCellEntries : List EmpiricalV2.EntryRecord :=
  (ImportSynthetic.run₀.captures ++ ImportSynthetic.run₁.captures).map fun (_, e) =>
    ⟨e.key, e.captures⟩

def observedDocument (contexts : List EmpiricalV2.ContextRecord) (runs : List V)
    (entries : List EmpiricalV2.EntryRecord) : V := .object [
  ("contexts", .array (contexts.map writeContextRecord)),
  ("entries", .array (entries.map ImportObservedChecks.entrySyntax)),
  ("expected", writeRef ImportSynthetic.artifact), ("format", .string "adamw-empirical/2"),
  ("id", .string "observed"), ("kind", .string "observed"),
  ("purpose", .string "synthetic"), ("runs", .array runs)]

theorem observedDocument_bytes (contexts : List EmpiricalV2.ContextRecord) (runs : List V)
    (entries : List EmpiricalV2.EntryRecord)
    (hc : canonical (observedDocument contexts runs entries) = true) :
    readObservedBytes (encodeDocument (observedDocument contexts runs entries)) =
      readObservedRecord (observedDocument contexts runs entries) := by
  simp only [readObservedBytes, decode_encodeDocument (observedDocument contexts runs entries) rfl hc,
    Option.bind_eq_bind, Option.bind_some]

def twoCellContexts : List EmpiricalV2.ContextRecord :=
  [ImportObservedChecks.context, secondRateContext]

def twoCellObservedSyntax : V :=
  observedDocument twoCellContexts [runSyntaxAt 0 "context", runSyntaxAt 1 "context1"]
    twoCellEntries

/-- The r0 epoch-1 capture of the non-winning cell is a failed capture (evaluation error, not
returned) that keeps its payload; every other entry is unchanged. -/
def failedCellEntries : List EmpiricalV2.EntryRecord :=
  ⟨⟨"experiment", "seed", 0, 0, 0⟩, [{ ImportSynthetic.capture
      (ImportSynthetic.payload "r0" 1 ImportSynthetic.one 0 ImportSynthetic.eighth 3) with
        returned := false, evaluationError := true }]⟩ :: twoCellEntries.drop 1

def failedCellObservedSyntax : V :=
  observedDocument twoCellContexts [runSyntaxAt 0 "context", runSyntaxAt 1 "context1"]
    failedCellEntries

/-- Each run names the other rate's context. -/
def swappedObservedSyntax : V :=
  observedDocument twoCellContexts [runSyntaxAt 0 "context1", runSyntaxAt 1 "context"]
    twoCellEntries

theorem twoCellObserved_bytes :
    readObservedBytes (encodeDocument twoCellObservedSyntax) =
      readObservedRecord twoCellObservedSyntax :=
  observedDocument_bytes twoCellContexts [runSyntaxAt 0 "context", runSyntaxAt 1 "context1"]
    twoCellEntries (by decide +kernel)

theorem failedCellObserved_bytes :
    readObservedBytes (encodeDocument failedCellObservedSyntax) =
      readObservedRecord failedCellObservedSyntax :=
  observedDocument_bytes twoCellContexts [runSyntaxAt 0 "context", runSyntaxAt 1 "context1"]
    failedCellEntries (by decide +kernel)

theorem swappedObserved_bytes :
    readObservedBytes (encodeDocument swappedObservedSyntax) =
      readObservedRecord swappedObservedSyntax :=
  observedDocument_bytes twoCellContexts [runSyntaxAt 0 "context1", runSyntaxAt 1 "context"]
    twoCellEntries (by decide +kernel)

def twoCellInput : DeclaredGridInput 2 1 where
  expectedBytes := encodeDocument twoCellExpectedSyntax
  observedBytes := encodeDocument twoCellObservedSyntax
  seed := "seed"
  segment _ := 0
  positions _ := [0, 0]

def failedCellInput : DeclaredGridInput 2 1 :=
  { twoCellInput with observedBytes := encodeDocument failedCellObservedSyntax }

def swappedInput : DeclaredGridInput 2 1 :=
  { twoCellInput with observedBytes := encodeDocument swappedObservedSyntax }

def twoCellDeclaration : ExpectedRecord :=
  (readValidExpectedRecord twoCellExpectedSyntax).get (by decide +kernel)

def twoCellRun (rate : Fin 2) : RunRecord :=
  ⟨{ ImportObservedChecks.key with rate := rate.val },
    [{ ImportObservedChecks.segment with context := if rate = 0 then "context" else "context1" }]⟩

def twoCellDocument (failed : Bool) : ObservedRecord :=
  { ImportObservedChecks.doc with
    contexts := twoCellContexts
    runs := [twoCellRun 0, twoCellRun 1]
    entries := if failed then failedCellEntries else twoCellEntries }

theorem twoCellExpected_decoded :
    readValidExpectedBytes (encodeDocument twoCellExpectedSyntax) = some twoCellDeclaration := by
  rw [twoCellExpected_bytes]
  decide +kernel

theorem twoCellObserved_decoded :
    readObservedBytes (encodeDocument twoCellObservedSyntax) = some (twoCellDocument false) := by
  rw [twoCellObserved_bytes]
  decide +kernel

theorem failedCellObserved_decoded :
    readObservedBytes (encodeDocument failedCellObservedSyntax) = some (twoCellDocument true) := by
  rw [failedCellObserved_bytes]
  decide +kernel

def twoCellSource (failed : Bool) (rate : Fin 2) : DeclaredRankSource :=
  let contextName := if rate = 0 then "context" else "context1"
  let original := if rate = 0 then ImportSynthetic.run₀ else ImportSynthetic.run₁
  let captures := if failed && decide (rate = 0) then
      (failedCellEntries.take 2).map fun e =>
        (0, (⟨"observed", ImportSynthetic.artifact, .synthetic, e.key,
          [contextName], e.captures⟩ : EmpiricalV2.Entry))
    else original.captures.map fun (j, entry) =>
      (j, { entry with segmentContexts := [contextName] })
  ⟨⟨twoCellDeclaration, twoCellExperiment, twoCellDocument failed,
      if rate = 0 then ImportObservedChecks.context else secondRateContext⟩,
    { original with segments := [contextName], captures := captures }⟩

theorem twoCell_source (failed : Bool) (rate : Fin 2) :
    (if failed then failedCellInput else twoCellInput).source ImportSynthetic.expected
      ImportSynthetic.designation twoCellExperiment (rate, 0) = some (twoCellSource failed rate) := by
  cases failed <;> fin_cases rate
  all_goals simp only [Bool.false_eq_true, ite_false, ite_true]
  all_goals apply (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mpr
  all_goals refine ⟨?_, ?_, ImportSynthetic.designation_agrees, ?_, ?_⟩
  all_goals first
    | (simp only [readImportDeclaration, failedCellInput, twoCellInput, twoCellExpected_decoded,
        twoCellObserved_decoded, failedCellObserved_decoded]; decide +kernel)
    | (refine ⟨twoCellRun 0, { ImportObservedChecks.segment with context := "context" },
        ImportObservedChecks.context, ?_, ?_, ?_⟩ <;> decide +kernel)
    | (refine ⟨twoCellRun 1, { ImportObservedChecks.segment with context := "context1" },
        secondRateContext, ?_, ?_, ?_⟩ <;> decide +kernel)
    | rfl

theorem twoCell_rank (rate : Fin 2) (checkpoint : Fin 2) :
    assessDeclaredRank ImportSynthetic.expected (twoCellSource false rate) checkpoint =
      .ok (checkpoint.val + 1, ExperimentComparisons.Examples.predictions
        (if rate = 0 then 3 else checkpoint.val + 1) 0) := by
  fin_cases rate <;> fin_cases checkpoint <;> decide +kernel

theorem twoCell_result
    (i : Fin 2 × Fin 1 × Fin twoCellExperiment.design.checkpoints.length) :
    twoCellInput.result ImportSynthetic.expected ImportSynthetic.designation twoCellExperiment i =
      .ok (i.2.2.val + 1, ExperimentComparisons.Examples.predictions
        (if i.1 = 0 then 3 else i.2.2.val + 1) 0) := by
  apply (DeclaredGridInput.result_ok _ _ _ _ _ _ _).mpr
  refine ⟨twoCellSource false i.1, ?_, ?_, twoCell_rank _ _⟩
  · obtain ⟨rate, decay, checkpoint⟩ := i
    fin_cases decay
    exact twoCell_source false rate
  · rfl

theorem swapped_source (rate : Fin 2) :
    (swappedInput.source ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (rate, 0)).isNone = true := by
  fin_cases rate
  all_goals simp only [DeclaredGridInput.source, DeclaredGridInput.key, swappedInput, twoCellInput,
    readDeclaredRankSource, readImportDeclaration, twoCellExpected_bytes, swappedObserved_bytes]
  all_goals decide +kernel

/-! ## Two cells: grid minimum -/

/-- The minimum rate, witness membership of cells (0, 0) and (1, 0), and the selected endpoint
(checkpoint index, budget, rate) of both cells. -/
def gridSummary {k : ℕ} (result : BestSummary 2 1 k) :
    ℚ × List Bool × List (ℕ × ℚ × ℚ) :=
  (result.minimumRate,
    [decide ((0, 0) ∈ result.witnesses), decide ((1, 0) ∈ result.witnesses)],
    [((result.endpoints (0, 0)).checkpoint.val, (result.endpoints (0, 0)).budget,
        (result.endpoints (0, 0)).rate),
      ((result.endpoints (1, 0)).checkpoint.val, (result.endpoints (1, 0)).budget,
        (result.endpoints (1, 0)).rate)])

def twoCellBest (records : DeclaredGridInput 2 1) (metric : ClassificationMetric) :
    Option (ℚ × List Bool × List (ℕ × ℚ × ℚ)) :=
  (records.best? ImportSynthetic.expected ImportSynthetic.designation
    ImportSynthetic.designation_agrees.1 twoCellExperiment twoCellExperiment_valid metric).map
    gridSummary

/-- Both cells select their final eligible checkpoint 1 (budget 2). The top-1 rates are 3/4
(rate 0.1) and 1/2 (rate 0.2), so the minimum is 1/2 with witness (1, 0) only. The top-5 rates
are both 0: the tied minimum keeps both cells as witnesses. -/
theorem two_cell_minimum :
    twoCellBest twoCellInput .top1 =
      some (1 / 2, [false, true], [(1, 2, 3 / 4), (1, 2, 1 / 2)]) ∧
    twoCellBest twoCellInput .top5 =
      some (0, [true, true], [(1, 2, 0), (1, 2, 0)]) := by
  repeat' constructor
  all_goals simp only [twoCellBest, DeclaredGridInput.best?, DeclaredGridInput.records, rankRecordsOf,
    twoCell_result]
  all_goals decide +kernel

/-- The failed capture stays an error at checkpoint 0 of the non-winning cell (0, 0), while
cell (1, 0) has two accepted results; the grid summary is not formed. -/
theorem failed_nonwinning_cell :
    (failedCellInput.source ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (0, 0)).map
      (fun source => (source.results ImportSynthetic.expected).map rankImportError?) =
      some [some .incompleteCapture, none] ∧
    (failedCellInput.source ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (1, 0)).map
      (fun source => (source.results ImportSynthetic.expected).map rankImportError?) =
      some [none, none] ∧
    (twoCellBest failedCellInput .top1).isNone = true := by
  have hs₀ := twoCell_source true 0
  have hs₁ := twoCell_source true 1
  simp only [ite_true] at hs₀ hs₁
  refine ⟨?_, ?_, ?_⟩
  · rw [hs₀]
    decide +kernel
  · rw [hs₁]
    decide +kernel
  · have he : failedCellInput.result ImportSynthetic.expected ImportSynthetic.designation
        twoCellExperiment (0, 0, twoCellFirstCheckpoint) = .error .incompleteCapture := by
      have hr : assessDeclaredRank ImportSynthetic.expected (twoCellSource true 0) 0 =
          .error .incompleteCapture := by decide +kernel
      exact (DeclaredGridInput.result_of_source failedCellInput ImportSynthetic.expected
        ImportSynthetic.designation twoCellExperiment (0, 0, twoCellFirstCheckpoint)
        (twoCellSource true 0) hs₀ rfl).trans hr
    have hn := failedCellInput.best?_none_of_error ImportSynthetic.expected
      ImportSynthetic.designation ImportSynthetic.designation_agrees.1 twoCellExperiment
      twoCellExperiment_valid .top1 (0, 0, twoCellFirstCheckpoint) .incompleteCapture he
    simp only [twoCellBest, hn, Option.map_none, Option.isNone_none]

/-- With the runs' contexts swapped, neither cell's observed `LR` word is its designated
coordinate word: both sources are rejected, and there is no grid summary. -/
theorem swapped_cell_contexts :
    (swappedInput.source ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (0, 0)).isNone = true ∧
    (swappedInput.source ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (1, 0)).isNone = true ∧
    (twoCellBest swappedInput .top1).isNone = true := by
  refine ⟨swapped_source 0, swapped_source 1, ?_⟩
  have hs := Option.isNone_iff_eq_none.mp (swapped_source 0)
  have he : swappedInput.result ImportSynthetic.expected ImportSynthetic.designation
      twoCellExperiment (0, 0, twoCellFirstCheckpoint) = .error .wrongRunIdentity := by
    exact DeclaredGridInput.result_of_none _ _ _ _ _ hs
  have hn := swappedInput.best?_none_of_error ImportSynthetic.expected
    ImportSynthetic.designation ImportSynthetic.designation_agrees.1 twoCellExperiment
    twoCellExperiment_valid .top1 (0, 0, twoCellFirstCheckpoint) .wrongRunIdentity he
  simp only [twoCellBest, hn, Option.map_none, Option.isNone_none]

end AdamW.Execution.ImportDeclaredGridChecks
