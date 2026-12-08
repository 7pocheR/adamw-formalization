import AdamW.ExecutionImportDeclaredGrid
import AdamW.ExecutionImportDeclaredRanksChecks

/-! Synthetic one-cell byte-input checks: accepted rank projections, rank-only eligibility,
failed captures, capture selections and experiment labels. No paper measurement or execution
provenance is introduced. -/

namespace AdamW.Execution.ImportDeclaredGridChecks

open EmpiricalV2 EmpiricalV2.Decode EmpiricalWire ExperimentDesign
open ImportExpectedChecks (designation expectedSyntax experimentSyntax evaluationSyntax)
open DesignDecodeChecks (setMember)
open ExpectedDecodeChecks (declarationV)
open CoordinateDecodeChecks (fraction coordinateSyntax)
open CoordinateGridChecks (tenthSyntax)

/-! ## One cell -/

abbrev experiment : ExperimentRecord :=
  { (readExperimentRecord experimentSyntax).get (by decide +kernel) with
    id := "experiment"
    method := .adamw
    convention := .normalizedDecay
    design := ⟨.epochs, ⟨2, 1⟩,
      [⟨"first", ⟨1, 1⟩, 1, 1⟩, ⟨"second", ⟨2, 1⟩, 2, 2⟩],
      [0, 1], .finalEligible, ⟨26, 2, 64, 2, 2, 1, true, true, true, .fixed⟩⟩ }
theorem experiment_parsed : readExperimentRecord experimentSyntax = some experiment := by
  decide +kernel
theorem experiment_valid : DesignValid experiment.design := by decide +kernel
def firstCheckpoint : Fin experiment.design.checkpoints.length := ⟨0, by decide +kernel⟩
def declaration : ExpectedRecord :=
  (readValidExpectedRecord expectedSyntax).get ImportExpectedChecks.expected_is_valid
def knownSource : DeclaredRankSource :=
  ⟨⟨declaration, experiment, ImportObservedChecks.doc, ImportObservedChecks.context⟩,
    ImportSynthetic.run₀⟩

theorem declaration_read :
    readImportDeclaration ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 =
        some knownSource.declaration := by
  simp only [readImportDeclaration, ImportExpectedChecks.expected_bytes,
    ImportObservedChecks.decoded_bytes]
  decide +kernel

theorem source_read :
    readDeclaredRankSource ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportObservedChecks.docSyntax) ImportObservedChecks.key 0 [0, 0] =
        some knownSource := by
  apply (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨declaration_read, ?_, ImportExpectedChecks.designation_agrees,
    ImportObservedChecks.selected_entries, ?_⟩
  · refine ⟨ImportObservedChecks.run, ImportObservedChecks.segment,
      ImportObservedChecks.context, ?_, ?_, ImportExpectedChecks.observed_options⟩
    · decide +kernel
    · decide +kernel
  · decide +kernel

def input : DeclaredGridInput 1 1 where
  expectedBytes := encodeDocument expectedSyntax
  observedBytes := encodeDocument ImportObservedChecks.docSyntax
  seed := "seed"
  segment _ := 0
  positions _ := [0, 0]

theorem source_at (cell : Fin 1 × Fin 1) :
    input.source ImportSynthetic.expected designation experiment cell = some knownSource := by
  obtain ⟨a, b⟩ := cell
  fin_cases a
  fin_cases b
  exact source_read

def summary (records : DeclaredGridInput 1 1) : Option (ℚ × ℕ × ℕ × ℚ × ℚ) :=
  (records.best? ImportSynthetic.expected designation ImportExpectedChecks.designation_agrees.1
    experiment experiment_valid .top1).map fun result =>
      (result.minimumRate, result.witnesses.card, (result.endpoints (0, 0)).checkpoint.val,
        (result.endpoints (0, 0)).budget, (result.endpoints (0, 0)).rate)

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

theorem rank_first : assessDeclaredRank ImportSynthetic.expected knownSource 0 =
    .ok (1, ExperimentComparisons.Examples.predictions 3 0) := by decide +kernel

theorem rank_second : assessDeclaredRank ImportSynthetic.expected knownSource 1 =
    .ok (2, ExperimentComparisons.Examples.predictions 3 0) := by decide +kernel

theorem rank_at (i : Fin 2) : assessDeclaredRank ImportSynthetic.expected knownSource i =
    .ok (i.val + 1, ExperimentComparisons.Examples.predictions 3 0) := by
  fin_cases i
  · exact rank_first
  · exact rank_second

theorem result_at (i : Fin 1 × Fin 1 × Fin experiment.design.checkpoints.length) :
    input.result ImportSynthetic.expected designation experiment i =
      .ok (i.2.2.val + 1, ExperimentComparisons.Examples.predictions 3 0) := by
  apply (DeclaredGridInput.result_ok input ImportSynthetic.expected designation experiment i
    (i.2.2.val + 1) (ExperimentComparisons.Examples.predictions 3 0)).mpr
  exact ⟨knownSource, source_at _, rfl, rank_at i.2.2⟩

theorem ordinary_summary : summary input = some (3 / 4, 1, 1, 2, 3 / 4) := by
  simp only [summary, DeclaredGridInput.best?, DeclaredGridInput.records, rankRecordsOf,
    result_at]
  decide +kernel

def sourceWithEntries (entries : List EmpiricalV2.EntryRecord) : DeclaredRankSource :=
  ⟨⟨declaration, experiment, { ImportObservedChecks.doc with entries := entries },
      ImportObservedChecks.context⟩,
    { ImportSynthetic.run₀ with captures := entries.map fun e =>
        (0, ⟨"observed", ImportSynthetic.artifact, .synthetic, e.key, ["context"], e.captures⟩) }⟩

def rankOnlySource : DeclaredRankSource :=
  sourceWithEntries ImportDeclaredRanksChecks.rankOnlyEntries

def failureSource : DeclaredRankSource :=
  sourceWithEntries ImportDeclaredRanksChecks.failureEntries

theorem rankOnly_source :
    readDeclaredRankSource ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportDeclaredRanksChecks.rankOnlySyntax) ImportObservedChecks.key 0 [0, 0] =
        some rankOnlySource := by
  apply (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ImportExpectedChecks.designation_agrees, ?_, ?_⟩
  · simp only [readImportDeclaration, ImportExpectedChecks.expected_bytes,
      ImportDeclaredRanksChecks.rankOnly_bytes]
    decide +kernel
  · refine ⟨ImportObservedChecks.run, ImportObservedChecks.segment,
      ImportObservedChecks.context, ?_, ?_, ImportExpectedChecks.observed_options⟩
    · decide +kernel
    · decide +kernel
  · rfl
  · rfl

theorem failure_source :
    readDeclaredRankSource ImportSynthetic.expected designation (encodeDocument expectedSyntax)
      (encodeDocument ImportDeclaredRanksChecks.failureSyntax) ImportObservedChecks.key 0 [0, 0] =
        some failureSource := by
  apply (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mpr
  refine ⟨?_, ?_, ImportExpectedChecks.designation_agrees, ?_, ?_⟩
  · simp only [readImportDeclaration, ImportExpectedChecks.expected_bytes,
      ImportDeclaredRanksChecks.failure_bytes]
    decide +kernel
  · refine ⟨ImportObservedChecks.run, ImportObservedChecks.segment,
      ImportObservedChecks.context, ?_, ?_, ImportExpectedChecks.observed_options⟩
    · decide +kernel
    · decide +kernel
  · rfl
  · rfl

theorem rankOnly_at (i : Fin 2) :
    assessDeclaredRank ImportSynthetic.expected rankOnlySource i =
      .ok (i.val + 1, ExperimentComparisons.Examples.predictions 3 0) := by
  fin_cases i <;> decide +kernel

theorem rankOnly_result
    (i : Fin 1 × Fin 1 × Fin experiment.design.checkpoints.length) :
    ({ input with observedBytes := encodeDocument ImportDeclaredRanksChecks.rankOnlySyntax } :
      DeclaredGridInput 1 1).result ImportSynthetic.expected designation experiment i =
        .ok (i.2.2.val + 1, ExperimentComparisons.Examples.predictions 3 0) := by
  apply (DeclaredGridInput.result_ok _ _ _ _ _ _ _).mpr
  refine ⟨rankOnlySource, ?_, rfl, rankOnly_at _⟩
  obtain ⟨rate, decay, checkpoint⟩ := i
  fin_cases rate
  fin_cases decay
  exact rankOnly_source

/-- Removing loss and training records does not change a rank-only minimum. -/
theorem rank_only_summary :
    summary { input with observedBytes := encodeDocument ImportDeclaredRanksChecks.rankOnlySyntax } =
      some (3 / 4, 1, 1, 2, 3 / 4) := by
  simp only [summary, DeclaredGridInput.best?, DeclaredGridInput.records, rankRecordsOf,
    rankOnly_result]
  decide +kernel

private theorem summary_none_of_error (records : DeclaredGridInput 1 1)
    (i : Fin 1 × Fin 1 × Fin experiment.design.checkpoints.length)
    (error : RankImportError)
    (h : records.result ImportSynthetic.expected designation experiment i = .error error) :
    (summary records).isNone = true := by
  have hb := records.best?_none_of_error ImportSynthetic.expected designation
    ImportExpectedChecks.designation_agrees.1 experiment experiment_valid .top1 i error h
  simp only [summary, hb, Option.map_none, Option.isNone_none]

/-- Rejected observations cannot be removed to obtain a smaller comparison
domain with a favorable minimum. -/
theorem failure_rank :
    assessDeclaredRank ImportSynthetic.expected failureSource 0 = .error .incompleteCapture := by
  decide +kernel

theorem failed_summary :
    (summary { input with observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax }).isNone =
      true := by
  apply summary_none_of_error _ (0, 0, firstCheckpoint) .incompleteCapture
  have hs : ({ input with observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax } :
      DeclaredGridInput 1 1).source ImportSynthetic.expected designation experiment (0, 0) =
        some failureSource := failure_source
  exact (DeclaredGridInput.result_of_source
    { input with observedBytes := encodeDocument ImportDeclaredRanksChecks.failureSyntax }
    ImportSynthetic.expected designation experiment (0, 0, firstCheckpoint)
    failureSource hs rfl).trans failure_rank

theorem changed_seed_or_selection :
    (summary { input with seed := "other" }).isNone = true ∧
    (summary { input with positions := fun _ => [0] }).isNone = true := by
  constructor
  · apply summary_none_of_error _ (0, 0, firstCheckpoint) .wrongRunIdentity
    have hn := ImportDeclaredRanksChecks.source_rejections.2.2.2.1
    simp only [importDeclaredRanks, Option.isNone_map] at hn
    have hs := Option.isNone_iff_eq_none.mp hn
    exact DeclaredGridInput.result_of_none _ _ _ _ _ (show
      ({ input with seed := "other" } : DeclaredGridInput 1 1).source
      ImportSynthetic.expected designation experiment (0, 0) = none from hs)
  · apply summary_none_of_error _ (0, 0, firstCheckpoint) .wrongRunIdentity
    have hn := ImportDeclaredRanksChecks.source_rejections.1
    simp only [importDeclaredRanks, Option.isNone_map] at hn
    have hs := Option.isNone_iff_eq_none.mp hn
    exact DeclaredGridInput.result_of_none _ _ _ _ _ (show
      ({ input with positions := fun _ => [0] } : DeclaredGridInput 1 1).source
      ImportSynthetic.expected designation experiment (0, 0) = none from hs)

/-- Changing only the caller's method label cannot relabel the decoded AdamW
observations as Adam. The design is unchanged, so the rejection is the full
experiment-record comparison, not a failed design-validity proof. -/
theorem changed_experiment_label :
    (input.best? ImportSynthetic.expected designation ImportExpectedChecks.designation_agrees.1
      { experiment with method := .adam } experiment_valid .top1).isNone = true := by
  have he : input.result ImportSynthetic.expected designation
      { experiment with method := .adam } (0, 0, firstCheckpoint) = .error .wrongExperiment := by
    have hn : knownSource.declaration.experiment ≠ { experiment with method := .adam } := by
      intro h
      have hm := congrArg ExperimentRecord.method h
      change (.adamw : Method) = .adam at hm
      cases hm
    exact DeclaredGridInput.result_of_wrong_experiment input ImportSynthetic.expected designation
      { experiment with method := .adam } (0, 0, firstCheckpoint) knownSource source_read hn
  rw [input.best?_none_of_error ImportSynthetic.expected designation
    ImportExpectedChecks.designation_agrees.1 { experiment with method := .adam }
    experiment_valid .top1 (0, 0, firstCheckpoint) .wrongExperiment he]
  rfl

end AdamW.Execution.ImportDeclaredGridChecks
