import AdamW.ExecutionCoordinates
import AdamW.ExecutionResults

/-!
# Execution options loaded from nominal grid coordinates

The grid retains paper coordinates as exact rationals. Each coordinate is
associated with a supplied decimal token, its specified binary64 word, and
that word's exact finite value. The execution options contain that value,
not the nominal rational. `ExecutionNativeCoordinates` separately connects
native loading and the environment's scalar interpretation to these options;
the definitions here use the explicit logical decimal loader only.

Distinct nominal coordinates need not load to distinct words. Accordingly no
injectivity of runtime options is inferred from injectivity of the paper grid.
Records remain indexed by the designated cells, even when options coincide.
-/

namespace AdamW.Execution

open MatchedLoss

open ExperimentComparisons ExperimentDesign RecordPremise

/-- A finite loaded value with its token and nominal-coordinate correspondence.
The equality to `value` concerns the word, not the nominal decimal rational. -/
structure FiniteCoordinate (nominal : ℚ) where
  token : Coordinates.SuppliedToken
  word : Coordinates.LoadedWord
  value : ℚ
  corresponds : Coordinates.Corresponds ⟨nominal⟩ token word
  finite : BinaryFloat.toRat word = some value

/-- Check the supplied token and word; reject unsupported tokens, mismatched
words, infinities and NaNs. No tolerance changes coordinate identity. -/
def finiteCoordinate? (nominal : ℚ) (token : Coordinates.SuppliedToken)
    (word : Coordinates.LoadedWord) : Option (FiniteCoordinate nominal) :=
  if hc : Coordinates.Corresponds ⟨nominal⟩ token word then
    match hv : BinaryFloat.toRat word with
    | some value => some ⟨token, word, value, hc, hv⟩
    | none => none
  else none

theorem finiteCoordinate?_fields {q : ℚ} {token : Coordinates.SuppliedToken}
    {word : Coordinates.LoadedWord} {c : FiniteCoordinate q}
    (h : finiteCoordinate? q token word = some c) :
    c.token = token ∧ c.word = word ∧ BinaryFloat.toRat word = some c.value := by
  unfold finiteCoordinate? at h
  split_ifs at h with hc
  · split at h
    · cases h
      exact ⟨rfl, rfl, by assumption⟩
    · simp at h

theorem finiteCoordinate?_accepts {q : ℚ} {token : Coordinates.SuppliedToken}
    {word : Coordinates.LoadedWord} {value : ℚ}
    (hc : Coordinates.Corresponds ⟨q⟩ token word)
    (hv : BinaryFloat.toRat word = some value) :
    ∃ c, finiteCoordinate? q token word = some c ∧ c.value = value := by
  refine ⟨⟨token, word, value, hc, hv⟩, ?_, rfl⟩
  unfold finiteCoordinate?
  rw [dif_pos hc]
  split
  · rename_i value' hv'
    have hvalue : value' = value := Option.some.inj (hv'.symm.trans hv)
    subst value'
    rfl
  · rename_i hv'
    rw [hv] at hv'
    cases hv'

theorem finiteCoordinate?_rejects {q : ℚ} {token : Coordinates.SuppliedToken}
    {word : Coordinates.LoadedWord}
    (h : ¬ Coordinates.Corresponds ⟨q⟩ token word) :
    finiteCoordinate? q token word = none := by
  simp [finiteCoordinate?, h]

/-- Loaded values for all nominal axes of a specified grid. -/
structure GridLoading {r d : ℕ} (grid : ParameterGrid r d) where
  rate : (i : Fin r) → FiniteCoordinate (grid.learningRate i)
  decay : (j : Fin d) → FiniteCoordinate (grid.decay j)

/-- Per-token checks that the specified loader is strictly nearest. These
checks do not assert correct loading by a native runtime. -/
def GridLoading.StrictlyChecked {r d : ℕ} {grid : ParameterGrid r d}
    (loading : GridLoading grid) : Prop :=
  (∀ i, (loading.rate i).token.strictlyChecked = true) ∧
    (∀ j, (loading.decay j).token.strictlyChecked = true)

instance {r d : ℕ} {grid : ParameterGrid r d} (loading : GridLoading grid) :
    Decidable loading.StrictlyChecked := by
  unfold GridLoading.StrictlyChecked
  infer_instance

variable {r d k n classes : ℕ} {grid : ParameterGrid r d}

/-- The additional domain check needed when observations are assembled solely
by runtime option keys. It is not implied by distinct nominal coordinates. -/
def GridLoading.Separated (loading : GridLoading grid) : Prop :=
  Function.Injective (fun i => (loading.rate i).value) ∧
    Function.Injective (fun j => (loading.decay j).value)

instance GridLoading.decidableSeparated (loading : GridLoading grid) :
    Decidable loading.Separated := by
  unfold GridLoading.Separated Function.Injective
  infer_instance

/-- Runtime option values are the loaded values of the designated cell. -/
def GridLoading.options (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) : Options :=
  { base with learningRate := (loading.rate cell.1).value, weightDecay := (loading.decay cell.2).value }

theorem GridLoading.options_fields (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) :
    (loading.options base cell).learningRate = (loading.rate cell.1).value ∧
    (loading.options base cell).weightDecay = (loading.decay cell.2).value ∧
    (loading.options base cell).network = base.network := ⟨rfl, rfl, rfl⟩

theorem GridLoading.options_words (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) :
    BinaryFloat.toRat (loading.rate cell.1).word =
        some (loading.options base cell).learningRate ∧
    BinaryFloat.toRat (loading.decay cell.2).word =
        some (loading.options base cell).weightDecay :=
  ⟨(loading.rate cell.1).finite, (loading.decay cell.2).finite⟩

theorem GridLoading.options_nominal (loading : GridLoading grid)
    (cell : Fin r × Fin d) :
    Coordinates.Corresponds ⟨grid.learningRate cell.1⟩
        (loading.rate cell.1).token (loading.rate cell.1).word ∧
    Coordinates.Corresponds ⟨grid.decay cell.2⟩
        (loading.decay cell.2).token (loading.decay cell.2).word :=
  ⟨(loading.rate cell.1).corresponds, (loading.decay cell.2).corresponds⟩

/-- Full equality with expected runtime options, not merely equality of cell
labels. Other fields retain the designated base values, including the seed. -/
def GridLoading.matchesOptions (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) (observed : Options) : Bool :=
  decide (observed = loading.options base cell)

theorem GridLoading.matchesOptions_iff (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) (observed : Options) :
    loading.matchesOptions base cell observed = true ↔ observed = loading.options base cell := by
  simp [GridLoading.matchesOptions]

/-- A nonexactly representable nominal rate cannot be substituted for the
runtime option in this loading. -/
theorem GridLoading.nominal_options_rejected (loading : GridLoading grid) (base : Options)
    (cell : Fin r × Fin d) (hne : (loading.rate cell.1).value ≠ grid.learningRate cell.1) :
    loading.matchesOptions base cell (gridOptions base grid cell) = false := by
  simp only [GridLoading.matchesOptions, decide_eq_false_iff_not]
  intro h
  exact hne (congrArg Options.learningRate h).symm

variable {C σ ρ : Type*} {m N : ℕ} {unit : BudgetUnit}
  {s : EvaluationSet n classes} {design : Design unit k}

/-- Production of prediction records under loaded options. The only execution
premise is production of each observation by the context's execution relation.
Extraction and transport to empirical quantities are derived below. -/
structure PredictionRecords.ProducedLoaded (records : PredictionRecords s design grid)
    (ctx : Context C σ ρ m N n classes) (base : Options) (loading : GridLoading grid) : Prop where
  declares : ∀ cell, (loading.options base cell).Declares records.method records.convention
  evaluation : s = ctx.input.evaluation
  budgetUnit : unit = .epochs
  budgets : ∀ i : Fin k, design.plan.budget i = ((base.startEpoch + (i : ℕ) : ℕ) : ℚ)
  horizon : design.horizon = (base.finalEpoch : ℚ)
  conditions : base.MatchesConditions N design.conditions
  produced : ∃ obs : Fin r × Fin d → Observation n classes,
    (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
      (∀ cell, (obs cell).checkpoints.length = k) ∧ records.entries = predictionEntries obs

theorem PredictionRecords.ProducedLoaded.measures
    {records : PredictionRecords s design grid} {ctx : Context C σ ρ m N n classes}
    {base : Options} {loading : GridLoading grid}
    (hp : PredictionRecords.ProducedLoaded records ctx base loading) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
        records.Measures ⟨records.method, records.convention⟩ (executionMeasure obs h) := by
  obtain ⟨obs, hprod, hlen, hentries⟩ := hp.produced
  refine ⟨obs, hlen, hprod, rfl, rfl, ?_⟩
  rw [hentries, predictionEntries_eq obs hlen]
  exact measuredEntries_supplies _

theorem PredictionRecords.ProducedLoaded.experiment_eq
    {records : PredictionRecords s design grid} {ctx : Context C σ ρ m N n classes}
    {base : Options} {loading : GridLoading grid}
    (hp : PredictionRecords.ProducedLoaded records ctx base loading) (hc : complete records.entries = true) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
        records.experiment hc = experimentOf records.method records.convention obs h := by
  obtain ⟨obs, h, hprod, hm⟩ := hp.measures
  exact ⟨obs, h, hprod, PredictionRecords.experiment_eq hm hc⟩

/-- Every imported cell has an executed result with the loaded options and
the same predictions used by the imported empirical experiment. -/
theorem PredictionRecords.ProducedLoaded.cell_result
    {records : PredictionRecords s design grid} {ctx : Context C σ ρ m N n classes}
    {base : Options} {loading : GridLoading grid}
    (hp : PredictionRecords.ProducedLoaded records ctx base loading) (hc : complete records.entries = true)
    (cell : Fin r × Fin d) :
    ∃ (R : RunResult C σ m n classes),
      R ∈ ctx.PermittedResults (loading.options base cell) ∧
      R.key = ctx.key (loading.options base cell) ∧
      ∃ (h : R.observe.checkpoints.length = k), ∀ i : Fin k,
        ((records.experiment hc).curves cell.1 cell.2).predictions i =
          (R.observe.checkpoints[i.val]'(by rw [h]; exact i.isLt)).2.predictions := by
  obtain ⟨obs, hlen, hprod, hexp⟩ := hp.experiment_eq hc
  obtain ⟨R, hR, hkey, hobs, -, -⟩ := Context.producedBy_facts (hprod cell)
  refine ⟨R, hR, hkey, ?_⟩
  have hlenR : R.observe.checkpoints.length = k := by rw [hobs]; exact hlen cell
  refine ⟨hlenR, ?_⟩
  intro i
  rw [hexp]
  simp only [experimentOf, executionMeasure, executionObservations]
  simp only [hobs]

/-- Loss records produced under the loaded rate and decay values. Batch
aggregation remains a proved function of observed loss inputs, not a premise
that the aggregate is correct. -/
structure LossRecords.ProducedLoaded
    {batchSizes : ObservationIndex r d k → List ℕ}
    (records : LossRecords s design grid batchSizes)
    (ctx : Context C σ ρ m N n classes) (base : Options) (loading : GridLoading grid) : Prop where
  declares : ∀ cell, (loading.options base cell).Declares records.method records.convention
  evaluation : s = ctx.input.evaluation
  budgetUnit : unit = .epochs
  budgets : ∀ i : Fin k, design.plan.budget i = ((base.startEpoch + (i : ℕ) : ℕ) : ℚ)
  horizon : design.horizon = (base.finalEpoch : ℚ)
  conditions : base.MatchesConditions N design.conditions
  produced : ∃ obs : Fin r × Fin d → Observation n classes,
    (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
      (∀ cell, (obs cell).checkpoints.length = k) ∧ records.entries = lossEntries obs

theorem LossRecords.ProducedLoaded.measures
    {batchSizes : ObservationIndex r d k → List ℕ}
    {records : LossRecords s design grid batchSizes} {ctx : Context C σ ρ m N n classes}
    {base : Options} {loading : GridLoading grid}
    (hp : LossRecords.ProducedLoaded records ctx base loading) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
        records.Measures ⟨records.method, records.convention⟩ (executionObservations obs h) := by
  obtain ⟨obs, hprod, hlen, hentries⟩ := hp.produced
  refine ⟨obs, hlen, hprod, rfl, rfl, ?_⟩
  rw [hentries, lossEntries_eq obs hlen]
  exact measuredEntries_supplies _

theorem LossRecords.ProducedLoaded.imported
    {batchSizes : ObservationIndex r d k → List ℕ}
    {records : LossRecords s design grid batchSizes} {ctx : Context C σ ρ m N n classes}
    {base : Options} {loading : GridLoading grid}
    (hp : LossRecords.ProducedLoaded records ctx base loading) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (loading.options base cell) (obs cell)) ∧
        ∀ e, records.imported = some e ↔
          ∃ conforming : RecordPremise.Conforming batchSizes (executionObservations obs h),
            (⟨records.method, records.convention⟩ : LossDesignation s design grid batchSizes).experiment
              (executionObservations obs h) conforming = e := by
  obtain ⟨obs, h, hprod, hm⟩ := hp.measures
  exact ⟨obs, h, hprod, fun e => RecordPremise.LossRecords.imported_eq_some_iff hm e⟩

/-- Two tables produced under loaded configurations in the same execution
context. Primitive correctness, actual execution and observed provenance are
separate from this conditional comparison. -/
structure ComparisonProducedLoaded {r' d' : ℕ} {grid' : ParameterGrid r' d'}
    (baseline : PredictionRecords s design grid) (candidate : PredictionRecords s design grid')
    (ctx : Context C σ ρ m N n classes) (baselineBase candidateBase : Options)
    (baselineLoading : GridLoading grid) (candidateLoading : GridLoading grid') : Prop where
  baselineProduced : PredictionRecords.ProducedLoaded baseline ctx baselineBase baselineLoading
  candidateProduced : PredictionRecords.ProducedLoaded candidate ctx candidateBase candidateLoading
  sameNetwork : baselineBase.network = candidateBase.network

theorem ComparisonProducedLoaded.network_cells {r' d' : ℕ} {grid' : ParameterGrid r' d'}
    {baseline : PredictionRecords s design grid} {candidate : PredictionRecords s design grid'}
    {ctx : Context C σ ρ m N n classes} {baselineBase candidateBase : Options}
    {baselineLoading : GridLoading grid} {candidateLoading : GridLoading grid'}
    (h : ComparisonProducedLoaded baseline candidate ctx baselineBase candidateBase
      baselineLoading candidateLoading) (a : Fin r × Fin d) (b : Fin r' × Fin d') :
    (baselineLoading.options baselineBase a).network =
      (candidateLoading.options candidateBase b).network := h.sameNetwork

end AdamW.Execution
