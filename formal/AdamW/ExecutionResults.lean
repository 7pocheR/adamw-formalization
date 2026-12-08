import AdamW.ExecutionRun
import AdamW.RecordPremise
import AdamW.RunStatistics

/-!
# From run results to consumed quantities; the production premise

* `Observation` is the consumed part of a run result: for every checkpoint its
  epoch number and the existing `CheckpointObservation` (batch sizes with exact
  losses and ranked test predictions).
* `Context.ProducedBy ctx o obs` is the external production premise for one
  observation: some permitted choice trace of the designated program on the
  designated input in the designated environment, with the context's network
  semantics and options `o`, yields a result whose observation is `obs`
  (`Context.producedBy_iff`). Its meaning: the observation of the physical
  run equals the observation of a permitted run of this model, in which the
  optimizer and the trainer control compute the program's syntax in the
  environment's operations and library and the network computes the
  designated semantics, with some realized explicit choices and delivered
  batches. It therefore asserts the arithmetic of the interpreted parts as
  well as the network computation; no environment of this interface is shown
  to be the arithmetic of a physical run. It contains no extraction, aggregation, selection,
  comparison, and no correspondence of the released program with the paper's
  algorithms. Whether an actual observation satisfies it is not decided here.
  Its content for losses and predictions is exactly that of the designated
  network semantics: under a semantics whose choices carry the outputs it
  holds for every observation of the right shape (synthetic module,
  `unconstrained_produces_any`). For a single-element choice type and a
  declared loader that admits one batch list it is the exact output relation
  (`Context.outputOf`, `Context.producedBy_iff_outputOf`); under the released
  loader every produced observation records batch sizes summing to the number
  of training examples (`Context.producedBy_examples`).
* `PredictionRecords.Produced` and `LossRecords.Produced` state the premise for
  supplied record tables over a declared grid: the declared method and
  convention are those of every cell's options; the records are scored on the
  designated input's test set; the design's budget unit is epochs, its
  checkpoints are the executed epochs and its horizon is the final epoch; its
  declared conditions match the options (`Options.MatchesConditions`); and
  every cell's entries are the observation of an execution under that cell's
  options.
* Connection to `RecordPremise`: under the production premise the supplied
  records satisfy `RecordPremise.PredictionRecords.Measures` (respectively
  `LossRecords.Measures`) with the execution-derived measurement function
  `executionMeasure` (respectively `executionObservations`), and any measurement
  function for which the records satisfy that premise equals it
  (`measure_eq_executionMeasure`). The imported experiment is `experimentOf`,
  so every transport theorem of `RecordPremise` yields a statement about the
  execution-derived quantities; each of its curves comes from a permitted
  result carrying that cell's key (`experimentOf_curve_result`), and the
  existing loss importer accepts produced loss records exactly when the
  observations list the declared batch sizes (`LossRecords.Produced.imported`).
* Identities: `KeyedObservation` pairs an observation with a structural
  `RunKey` and a free label. `lookup` and `assemble` select by key equality and
  never consult labels; duplicated or missing keys are rejected; assembly
  preserves the production premise of every supplied run (`assemble_produced`,
  `assembleSeeds_produced`). A key identifies designations, not an execution:
  lookup does not establish which execution produced a supplied observation;
  that is the production premise of the supplied run, a hypothesis of
  `assemble_produced`.
  `assembleSeeds` collects the runs of a declared finite list of seeds whose
  keys differ from a designated key only in the seed; runs whose other key
  fields differ are never used. `seedMean` and `seedRange` are descriptive
  statistics of the per-seed values; no coverage or confidence property is
  attached to them.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign MatchedLoss RecordPremise

variable {C σ ρ : Type*} {m N n classes : ℕ}

/-! ## Observations and the production premise -/

/-- The consumed part of a run result. -/
structure Observation (n classes : ℕ) where
  checkpoints : List (ℕ × CheckpointObservation n classes)

def RunResult.observe (R : RunResult C σ m n classes) : Observation n classes :=
  ⟨R.checkpoints.map fun c => (c.epoch, c.observation)⟩

/-- Plain content of a checkpoint: epoch, batch records and rank table. -/
def checkpointPlain (c : ℕ × CheckpointObservation n classes) :
    ℕ × List BatchLoss × (Fin n → Fin 5 → Fin classes) :=
  (c.1, c.2.batches, c.2.predictions.rank)

theorem checkpointPlain_injective :
    Function.Injective (checkpointPlain : ℕ × CheckpointObservation n classes → _) := by
  rintro ⟨e, ⟨bs, ⟨rk, hd⟩⟩⟩ ⟨e', ⟨bs', ⟨rk', hd'⟩⟩⟩ h
  simp only [checkpointPlain, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- Observations are compared through their plain content. -/
instance : DecidableEq (Observation n classes) := fun a b =>
  decidable_of_iff (a.checkpoints.map checkpointPlain = b.checkpoints.map checkpointPlain) (by
    constructor
    · intro h
      cases a
      cases b
      congr 1
      exact (List.map_injective_iff.mpr checkpointPlain_injective) h
    · intro h
      rw [h])

/-- External production premise for one observation. -/
def Context.ProducedBy (ctx : Context C σ ρ m N n classes) (o : Options)
    (obs : Observation n classes) : Prop :=
  ∃ τ R, ctx.Executes o τ R ∧ R.observe = obs

variable {ctx : Context C σ ρ m N n classes} {o : Options}

/-- An observation produced by the specified execution comes from a permitted
result with the run's own key, has one checkpoint per configured epoch, and
lists the epochs `startEpoch, startEpoch + 1, ...`. -/
theorem Context.producedBy_facts {obs : Observation n classes} (h : ctx.ProducedBy o obs) :
    ∃ R ∈ ctx.PermittedResults o, R.key = ctx.key o ∧ R.observe = obs ∧
      obs.checkpoints.length = o.epochCount ∧
      obs.checkpoints.map Prod.fst = List.range' o.startEpoch o.epochCount := by
  obtain ⟨τ, R, hex, rfl⟩ := h
  obtain ⟨hk, hl, he⟩ := Context.executes_checkpoints hex
  refine ⟨R, ⟨τ, hex⟩, hk, rfl, ?_, ?_⟩
  · simp [RunResult.observe, hl]
  · simp only [RunResult.observe, List.map_map]
    exact he

/-- The production premise is the existence of a permitted trace whose result
has the observation. -/
theorem Context.producedBy_iff (obs : Observation n classes) :
    ctx.ProducedBy o obs ↔
      ∃ τ, ctx.Permitted o τ ∧ (ctx.run o τ).map RunResult.observe = some obs := by
  constructor
  · rintro ⟨τ, R, ⟨hp, hrun⟩, rfl⟩
    exact ⟨τ, hp, by simp only [hrun, Option.map_some]⟩
  · rintro ⟨τ, hp, h⟩
    obtain ⟨R, hrun, hobs⟩ := Option.map_eq_some_iff.mp h
    exact ⟨τ, R, ⟨hp, hrun⟩, hobs⟩

/-- Under the released loader every produced observation records, at every
checkpoint, batch sizes that sum to the number of training examples: an
observation violating this is not produced by any permitted execution. -/
theorem Context.producedBy_examples
    (hl : ∀ o e bs, ctx.loader o e bs → releasedLoader N o e bs)
    {obs : Observation n classes} (h : ctx.ProducedBy o obs) :
    ∀ c ∈ obs.checkpoints, totalExamples c.2.batches = N := by
  obtain ⟨τ, R, hex, rfl⟩ := h
  intro c hc
  simp only [RunResult.observe, List.mem_map] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  exact Context.executes_examples hl hex r hr

/-- The formal executions in a context whose program is instrumented with
capture files are those of the context with the program itself: an
observation is produced in one exactly when it is produced in the other. The
run keys differ (`Program.withCapture_key_ne`). That the physical capture
leaves the run's computation unchanged is the external part. -/
theorem Context.producedBy_withCapture (capture : List PinnedFile) (description : String)
    (obs : Observation n classes) :
    ({ ctx with program := ctx.program.withCapture capture description } :
        Context C σ ρ m N n classes).ProducedBy o obs ↔ ctx.ProducedBy o obs := by
  have hrun : ∀ τ : ChoiceTrace ρ N,
      (({ ctx with program := ctx.program.withCapture capture description } :
          Context C σ ρ m N n classes).run o τ).map RunResult.observe =
        (ctx.run o τ).map RunResult.observe := by
    intro τ
    simp only [Context.run, Option.map_map]
    rfl
  rw [Context.producedBy_iff, Context.producedBy_iff]
  constructor
  · rintro ⟨τ, hp, h⟩
    exact ⟨τ, hp, (hrun τ).symm.trans h⟩
  · rintro ⟨τ, hp, h⟩
    exact ⟨τ, hp, (hrun τ).trans h⟩

/-- The observation of the canonical trace: the exact output of a context
whose choice type has a single element and whose declared loader admits the
batch list `L o`; none outside the interpreted domain. -/
def Context.outputOf [Inhabited ρ] (ctx : Context C σ ρ m N n classes)
    (L : Options → List (List (Fin N))) (o : Options) : Option (Observation n classes) :=
  (ctx.run o (canonicalTrace (L o) o.epochCount)).map RunResult.observe

/-- For a single-element choice type and a declared loader that admits one
batch list, an observation is produced exactly when it is the observation of
the exact output computed with the context's network semantics and the
program's own interpretation. -/
theorem Context.producedBy_iff_outputOf [Unique ρ] {L : Options → List (List (Fin N))}
    (hL : ∀ o e bs, ctx.loader o e bs ↔ bs = L o) (obs : Observation n classes) :
    ctx.ProducedBy o obs ↔ ctx.outputOf L o = some obs := by
  constructor
  · rintro ⟨τ, R, hex, rfl⟩
    obtain ⟨-, hrun⟩ := (Context.executes_iff_canonical hL).mp hex
    simp only [Context.outputOf, hrun, Option.map_some]
  · intro h
    obtain ⟨R, hrun, hobs⟩ := Option.map_eq_some_iff.mp h
    exact ⟨_, R, (Context.executes_iff_canonical hL).mpr ⟨rfl, hrun⟩, hobs⟩

/-! ## Grid options and records built from observations -/

/-- Options of grid cell `(a, b)`: the base options with the cell's learning
rate and weight decay. -/
def gridOptions {r d : ℕ} (base : Options) (grid : ParameterGrid r d) (cell : Fin r × Fin d) :
    Options :=
  { base with learningRate := grid.learningRate cell.1, weightDecay := grid.decay cell.2 }

/-- Distinct cells have distinct options, hence distinct run keys. -/
theorem gridOptions_injective {r d : ℕ} (base : Options) (grid : ParameterGrid r d) :
    Function.Injective (gridOptions base grid) := by
  intro x y h
  have hr : grid.learningRate x.1 = grid.learningRate y.1 := congrArg Options.learningRate h
  have hd : grid.decay x.2 = grid.decay y.2 := congrArg Options.weightDecay h
  exact Prod.ext (grid.learningRate_unique hr) (grid.decay_unique hd)

theorem key_gridOptions_injective {r d : ℕ} (ctx : Context C σ ρ m N n classes) (base : Options)
    (grid : ParameterGrid r d) : Function.Injective fun cell => ctx.key (gridOptions base grid cell) :=
  fun _ _ h => gridOptions_injective base grid (congrArg RunKey.options h)

/-- Grid cells change only the learning rate and the weight decay, never the
network values. -/
theorem gridOptions_network {r d : ℕ} (base : Options) (grid : ParameterGrid r d)
    (cell : Fin r × Fin d) : (gridOptions base grid cell).network = base.network := rfl

variable {r d k : ℕ}

/-- The entry of an observation at checkpoint `i`: complete with the recorded
data, or missing when the observation has no `i`-th checkpoint. -/
def Observation.entry (obs : Observation n classes) (i : ℕ) :
    ResultEntry (CheckpointObservation n classes) :=
  match obs.checkpoints[i]? with
  | some c => ⟨.complete, some c.2⟩
  | none => ⟨.missing, none⟩

/-- Prediction entries of a family of observations over a grid. -/
def predictionEntries (obs : Fin r × Fin d → Observation n classes) :
    Fin r × Fin d × Fin k → ResultEntry (RankedPredictions n classes) :=
  fun i => match (obs (i.1, i.2.1)).checkpoints[(i.2.2 : ℕ)]? with
    | some c => ⟨.complete, some c.2.predictions⟩
    | none => ⟨.missing, none⟩

/-- Loss-observation entries of a family of observations over a grid. -/
def lossEntries (obs : Fin r × Fin d → Observation n classes) :
    ObservationIndex r d k → ResultEntry (CheckpointObservation n classes) :=
  fun i => (obs (i.1, i.2.1)).entry i.2.2

/-- The checkpoint data of cell `(a, b)` at its `i`-th checkpoint, when every
cell's observation has exactly `k` checkpoints. -/
def executionObservations (obs : Fin r × Fin d → Observation n classes)
    (h : ∀ cell, (obs cell).checkpoints.length = k) :
    ObservationIndex r d k → CheckpointObservation n classes :=
  fun i => ((obs (i.1, i.2.1)).checkpoints[(i.2.2 : ℕ)]'(by rw [h]; exact i.2.2.isLt)).2

/-- The execution-derived measurement function: test predictions of cell
`(a, b)` at its `i`-th checkpoint. -/
def executionMeasure (obs : Fin r × Fin d → Observation n classes)
    (h : ∀ cell, (obs cell).checkpoints.length = k) :
    Fin r × Fin d × Fin k → RankedPredictions n classes :=
  fun i => (executionObservations obs h i).predictions

theorem predictionEntries_eq (obs : Fin r × Fin d → Observation n classes)
    (h : ∀ cell, (obs cell).checkpoints.length = k) :
    (predictionEntries obs : Fin r × Fin d × Fin k → _) = measuredEntries (executionMeasure obs h) := by
  funext i
  have hi : (i.2.2 : ℕ) < (obs (i.1, i.2.1)).checkpoints.length := by rw [h]; exact i.2.2.isLt
  simp only [predictionEntries, measuredEntries, executionMeasure, executionObservations,
    List.getElem?_eq_getElem hi]

theorem lossEntries_eq (obs : Fin r × Fin d → Observation n classes)
    (h : ∀ cell, (obs cell).checkpoints.length = k) :
    (lossEntries obs : ObservationIndex r d k → _) = measuredEntries (executionObservations obs h) := by
  funext i
  have hi : (i.2.2 : ℕ) < (obs (i.1, i.2.1)).checkpoints.length := by rw [h]; exact i.2.2.isLt
  simp only [lossEntries, Observation.entry, measuredEntries, executionObservations,
    List.getElem?_eq_getElem hi]

variable {unit : BudgetUnit} {s : EvaluationSet n classes} {design : Design unit k}
  {grid : ParameterGrid r d}

/-- Prediction records written from a family of observations. -/
def predictionRecordsOf (method : Method) (convention : CoefficientConvention)
    (obs : Fin r × Fin d → Observation n classes) : PredictionRecords s design grid :=
  ⟨method, convention, predictionEntries obs⟩

/-- The experiment of the execution-derived measurements: its curve at cell
`(a, b)` lists the test predictions of that cell's observation. -/
def experimentOf (method : Method) (convention : CoefficientConvention)
    (obs : Fin r × Fin d → Observation n classes) (h : ∀ cell, (obs cell).checkpoints.length = k) :
    Experiment s design grid :=
  ⟨method, convention, fun a b => ⟨fun i => executionMeasure obs h (a, b, i)⟩⟩

theorem experimentOf_eq_designated (method : Method) (convention : CoefficientConvention)
    (obs : Fin r × Fin d → Observation n classes) (h : ∀ cell, (obs cell).checkpoints.length = k) :
    (experimentOf method convention obs h : Experiment s design grid) =
      (⟨method, convention⟩ : PredictionDesignation s design grid).experiment
        (executionMeasure obs h) := rfl

/-- Under the production premise for every cell, each curve of the
execution-derived experiment lists the test predictions of the observation of a
permitted result whose key is the key of that cell's options: no curve comes
from a run of other options, input, environment or program. -/
theorem experimentOf_curve_result (method : Method) (convention : CoefficientConvention)
    {obs : Fin r × Fin d → Observation n classes} (h : ∀ cell, (obs cell).checkpoints.length = k)
    {base : Options} (hprod : ∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell))
    (a : Fin r) (b : Fin d) :
    ∃ R ∈ ctx.PermittedResults (gridOptions base grid (a, b)),
      R.key = ctx.key (gridOptions base grid (a, b)) ∧ R.observe = obs (a, b) ∧
        ∀ i, ((experimentOf method convention obs h : Experiment s design grid).curves a b).predictions i =
          executionMeasure obs h (a, b, i) := by
  obtain ⟨R, hR, hk, ho, -, -⟩ := Context.producedBy_facts (hprod (a, b))
  exact ⟨R, hR, hk, ho, fun _ => rfl⟩

/-! ## Production premise for supplied records -/

/-- External production premise for supplied prediction records: the
declared method and convention are those of every cell's options; the records
are scored on the designated input's test set; the design's budget unit is
epochs, its checkpoints are the executed epochs `startEpoch, startEpoch + 1,
...` and its horizon is the final epoch; its declared conditions match the
base options and the number of training examples; and there are
observations, one per cell, each produced by the specified execution under
that cell's options and with one checkpoint per declared checkpoint, whose
test predictions are the supplied entries. -/
structure PredictionRecords.Produced (records : PredictionRecords s design grid)
    (ctx : Context C σ ρ m N n classes) (base : Options) : Prop where
  declares : ∀ cell, (gridOptions base grid cell).Declares records.method records.convention
  evaluation : s = ctx.input.evaluation
  budgetUnit : unit = .epochs
  budgets : ∀ i : Fin k, design.plan.budget i = ((base.startEpoch + (i : ℕ) : ℕ) : ℚ)
  horizon : design.horizon = (base.finalEpoch : ℚ)
  conditions : base.MatchesConditions N design.conditions
  produced : ∃ obs : Fin r × Fin d → Observation n classes,
    (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
      (∀ cell, (obs cell).checkpoints.length = k) ∧ records.entries = predictionEntries obs

/-- Under the production premise the records satisfy the record premise with
the execution-derived measurement function. -/
theorem PredictionRecords.Produced.measures {records : PredictionRecords s design grid}
    {base : Options} (hp : PredictionRecords.Produced records ctx base) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
        records.Measures ⟨records.method, records.convention⟩ (executionMeasure obs h) := by
  obtain ⟨obs, hprod, hlen, hentries⟩ := hp.produced
  refine ⟨obs, hlen, hprod, rfl, rfl, ?_⟩
  rw [hentries, predictionEntries_eq obs hlen]
  exact measuredEntries_supplies _

/-- Any measurement function for which records satisfy the record premise is
the execution-derived one, when the records were written from executed
observations. -/
theorem measure_eq_executionMeasure {records : PredictionRecords s design grid}
    {designation : PredictionDesignation s design grid}
    {measure : Fin r × Fin d × Fin k → RankedPredictions n classes}
    (premise : records.Measures designation measure) {obs : Fin r × Fin d → Observation n classes}
    (h : ∀ cell, (obs cell).checkpoints.length = k) (hentries : records.entries = predictionEntries obs) :
    measure = executionMeasure obs h := by
  have hs : SuppliesMeasurements records.entries (executionMeasure obs h) := by
    rw [hentries, predictionEntries_eq obs h]
    exact measuredEntries_supplies _
  exact supplies_unique premise.supplies hs

/-- Under the production premise the experiment imported by the existing
importer from complete records is the experiment of the execution-derived
measurements, so every transport theorem of `RecordPremise` applies to it. -/
theorem PredictionRecords.Produced.experiment_eq {records : PredictionRecords s design grid}
    {base : Options} (hp : PredictionRecords.Produced records ctx base)
    (hc : complete records.entries = true) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
        records.experiment hc = experimentOf records.method records.convention obs h := by
  obtain ⟨obs, h, hprod, hm⟩ := hp.measures
  exact ⟨obs, h, hprod, PredictionRecords.experiment_eq hm hc⟩

/-- A supplied entry that differs from the predictions written from given
observations shows that the records are not written from those observations;
with a unique produced observation per cell this excludes the production
premise (as the synthetic check `changed_records` shows). -/
theorem PredictionRecords.not_produced_of_entry {records : PredictionRecords s design grid}
    {obs : Fin r × Fin d → Observation n classes} (i : Fin r × Fin d × Fin k)
    (hne : records.entries i ≠ predictionEntries obs i) :
    records.entries ≠ predictionEntries obs :=
  fun h => hne (congrFun h i)

/-- External production premise for the two prediction-record tables of a
comparison in one context: both tables satisfy the production premise in the
same context (the same program, input, environment, network semantics and
declared loader set), and the base options of the two tables have the same
network values, so that every run of both tables has the same network
functions and the runs differ only through the trainer control and the
optimizer call (`runEpochs_options`). -/
structure ComparisonProduced {r' d' : ℕ} {grid' : ParameterGrid r' d'}
    (baseline : PredictionRecords s design grid) (candidate : PredictionRecords s design grid')
    (ctx : Context C σ ρ m N n classes) (baselineBase candidateBase : Options) : Prop where
  baselineProduced : PredictionRecords.Produced baseline ctx baselineBase
  candidateProduced : PredictionRecords.Produced candidate ctx candidateBase
  sameNetwork : baselineBase.network = candidateBase.network

/-- Under the comparison premise every cell of both tables has the same network
values. -/
theorem ComparisonProduced.network_cells {r' d' : ℕ} {grid' : ParameterGrid r' d'}
    {baseline : PredictionRecords s design grid} {candidate : PredictionRecords s design grid'}
    {baselineBase candidateBase : Options}
    (h : ComparisonProduced baseline candidate ctx baselineBase candidateBase)
    (a : Fin r × Fin d) (b : Fin r' × Fin d') :
    (gridOptions baselineBase grid a).network = (gridOptions candidateBase grid' b).network := by
  rw [gridOptions_network, gridOptions_network]
  exact h.sameNetwork

variable {batchSizes : ObservationIndex r d k → List ℕ}

/-- External production premise for supplied loss records, with the same
evaluation-set, budget, horizon and condition requirements as for prediction
records. -/
structure LossRecords.Produced (records : LossRecords s design grid batchSizes)
    (ctx : Context C σ ρ m N n classes) (base : Options) : Prop where
  declares : ∀ cell, (gridOptions base grid cell).Declares records.method records.convention
  evaluation : s = ctx.input.evaluation
  budgetUnit : unit = .epochs
  budgets : ∀ i : Fin k, design.plan.budget i = ((base.startEpoch + (i : ℕ) : ℕ) : ℚ)
  horizon : design.horizon = (base.finalEpoch : ℚ)
  conditions : base.MatchesConditions N design.conditions
  produced : ∃ obs : Fin r × Fin d → Observation n classes,
    (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
      (∀ cell, (obs cell).checkpoints.length = k) ∧ records.entries = lossEntries obs

theorem LossRecords.Produced.measures {records : LossRecords s design grid batchSizes}
    {base : Options} (hp : LossRecords.Produced records ctx base) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
        records.Measures ⟨records.method, records.convention⟩ (executionObservations obs h) := by
  obtain ⟨obs, hprod, hlen, hentries⟩ := hp.produced
  refine ⟨obs, hlen, hprod, rfl, rfl, ?_⟩
  rw [hentries, lossEntries_eq obs hlen]
  exact measuredEntries_supplies _

/-- Under the production premise the existing loss importer accepts the records
exactly when the execution-derived observations list the declared batch sizes,
and then returns the loss experiment of those observations. -/
theorem LossRecords.Produced.imported {records : LossRecords s design grid batchSizes}
    {base : Options} (hp : LossRecords.Produced records ctx base) :
    ∃ (obs : Fin r × Fin d → Observation n classes)
      (h : ∀ cell, (obs cell).checkpoints.length = k),
      (∀ cell, ctx.ProducedBy (gridOptions base grid cell) (obs cell)) ∧
        ∀ e, records.imported = some e ↔
          ∃ conforming : Conforming batchSizes (executionObservations obs h),
            (⟨records.method, records.convention⟩ : LossDesignation s design grid batchSizes).experiment
              (executionObservations obs h) conforming = e := by
  obtain ⟨obs, h, hprod, hm⟩ := hp.measures
  exact ⟨obs, h, hprod, fun e => RecordPremise.LossRecords.imported_eq_some_iff hm e⟩

/-! ## Keys, lookup and assembly -/

/-- A supplied observation with its declared structural key and a free label. -/
structure KeyedObservation (n classes : ℕ) where
  label : String
  key : RunKey
  observation : Observation n classes

/-- The observation supplied under `key`: exactly one supplied entry must
carry it. Labels are not consulted. -/
def lookup (supplied : List (KeyedObservation n classes)) (key : RunKey) :
    Option (Observation n classes) :=
  match supplied.filter (fun x => decide (x.key = key)) with
  | [x] => some x.observation
  | _ => none

theorem lookup_sound {supplied : List (KeyedObservation n classes)} {key : RunKey}
    {obs : Observation n classes} (h : lookup supplied key = some obs) :
    ∃ x ∈ supplied, x.key = key ∧ x.observation = obs := by
  unfold lookup at h
  rcases hf : supplied.filter (fun x => decide (x.key = key)) with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rw [hf] at h
    simp at h
  · rw [hf] at h
    have hmem : x ∈ supplied.filter (fun x => decide (x.key = key)) := by rw [hf]; simp
    rw [List.mem_filter] at hmem
    exact ⟨x, hmem.1, by simpa using hmem.2, Option.some.inj h⟩
  · rw [hf] at h
    simp at h

/-- Changing labels does not change the result of a lookup. -/
theorem lookup_relabel (supplied : List (KeyedObservation n classes)) (key : RunKey)
    (relabel : KeyedObservation n classes → String) :
    lookup (supplied.map fun x => { x with label := relabel x }) key = lookup supplied key := by
  unfold lookup
  rw [List.filter_map]
  have hp : ((fun x : KeyedObservation n classes => decide (x.key = key)) ∘
      fun x : KeyedObservation n classes => { x with label := relabel x }) =
        fun x => decide (x.key = key) := rfl
  rw [hp]
  rcases hf : supplied.filter (fun x => decide (x.key = key)) with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;>
    simp [hf]

/-- An entry under another key is never used. -/
theorem lookup_cons_other (x : KeyedObservation n classes) (supplied : List (KeyedObservation n classes))
    {key : RunKey} (h : x.key ≠ key) : lookup (x :: supplied) key = lookup supplied key := by
  unfold lookup
  rw [List.filter_cons_of_neg (by simpa using h)]

/-- Two supplied entries under the same key are rejected, whatever their labels
and observations. -/
theorem lookup_duplicate {supplied : List (KeyedObservation n classes)} {key : RunKey}
    (h : 2 ≤ (supplied.filter fun x => decide (x.key = key)).length) : lookup supplied key = none := by
  unfold lookup
  rcases hf : supplied.filter (fun x => decide (x.key = key)) with _ | ⟨x, _ | ⟨y, rest⟩⟩
  · rw [hf]
  · rw [hf] at h
    simp at h
  · rw [hf]

/-- A key under which nothing is supplied is rejected. -/
theorem lookup_absent {supplied : List (KeyedObservation n classes)} {key : RunKey}
    (h : ∀ x ∈ supplied, x.key ≠ key) : lookup supplied key = none := by
  unfold lookup
  rw [List.filter_eq_nil_iff.mpr (fun x hx => by simpa using h x hx)]

/-- Assembly of one observation per designated key over a finite index type. -/
def assemble {ι : Type*} [Fintype ι] (designated : ι → RunKey)
    (supplied : List (KeyedObservation n classes)) : Option (ι → Observation n classes) :=
  if h : ∀ i, (lookup supplied (designated i)).isSome = true then
    some fun i => (lookup supplied (designated i)).get (h i)
  else none

theorem assemble_sound {ι : Type*} [Fintype ι] {designated : ι → RunKey}
    {supplied : List (KeyedObservation n classes)} {f : ι → Observation n classes}
    (h : assemble designated supplied = some f) (i : ι) :
    ∃ x ∈ supplied, x.key = designated i ∧ x.observation = f i := by
  unfold assemble at h
  split at h
  · rename_i hall
    cases Option.some.inj h
    exact lookup_sound (Option.some_get (hall i)).symm
  · cases h

theorem assemble_eq_none {ι : Type*} [Fintype ι] {designated : ι → RunKey}
    {supplied : List (KeyedObservation n classes)} (i : ι)
    (h : lookup supplied (designated i) = none) : assemble designated supplied = none := by
  unfold assemble
  split
  · rename_i hall
    have := hall i
    rw [h] at this
    cases this
  · rfl

/-- Supplied runs, each produced under the options of its declared key in the
designated context, assemble into one observation per index produced under
that index's options: assembly by key preserves the production premise, and
labels play no part in it. -/
theorem assemble_produced {ι : Type*} [Fintype ι] (ctx : Context C σ ρ m N n classes)
    (opts : ι → Options) {supplied : List (KeyedObservation n classes)}
    (hsup : ∀ x ∈ supplied, x.key = ctx.key x.key.options ∧ ctx.ProducedBy x.key.options x.observation)
    {f : ι → Observation n classes} (h : assemble (fun i => ctx.key (opts i)) supplied = some f) :
    ∀ i, ctx.ProducedBy (opts i) (f i) := by
  intro i
  obtain ⟨x, hx, hkey, hobs⟩ := assemble_sound h i
  obtain ⟨-, hprod⟩ := hsup x hx
  have ho : x.key.options = opts i := congrArg RunKey.options hkey
  rw [ho, hobs] at hprod
  exact hprod

/-! ## Repeated runs over declared seeds -/

/-- The key with the seed replaced. -/
def RunKey.withSeed (key : RunKey) (seed : ℕ) : RunKey :=
  { key with options := { key.options with seed := seed } }

/-- Two keys agree in every field except possibly the seed. -/
def RunKey.SameExceptSeed (key key' : RunKey) : Prop := key.withSeed 0 = key'.withSeed 0

instance (key key' : RunKey) : Decidable (key.SameExceptSeed key') :=
  inferInstanceAs (Decidable (_ = _))

theorem RunKey.withSeed_same (key : RunKey) (seed : ℕ) : (key.withSeed seed).SameExceptSeed key := rfl

/-- One observation per listed seed, looked up under the designated key with
that seed. -/
def collectSeeds (base : RunKey) (supplied : List (KeyedObservation n classes)) :
    List ℕ → Option (List (ℕ × Observation n classes))
  | [] => some []
  | seed :: seeds => do
      let obs ← lookup supplied (base.withSeed seed)
      let rest ← collectSeeds base supplied seeds
      pure ((seed, obs) :: rest)

/-- One observation per declared seed, looked up under the designated key with
that seed; none unless the declared seeds are distinct, so that no supplied
run is used twice. -/
def assembleSeeds (base : RunKey) (supplied : List (KeyedObservation n classes)) (seeds : List ℕ) :
    Option (List (ℕ × Observation n classes)) :=
  if seeds.Nodup then collectSeeds base supplied seeds else none

theorem collectSeeds_sound (base : RunKey) (supplied : List (KeyedObservation n classes)) :
    ∀ (seeds : List ℕ) (runs : List (ℕ × Observation n classes)),
      collectSeeds base supplied seeds = some runs →
      runs.map Prod.fst = seeds ∧
        ∀ p ∈ runs, ∃ x ∈ supplied, x.key = base.withSeed p.1 ∧ x.observation = p.2
  | [], runs, h => by
      simp only [collectSeeds, Option.some.injEq] at h
      subst h
      simp
  | seed :: seeds, runs, h => by
      simp only [collectSeeds, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨obs, hobs, rest, hrest, rfl⟩ := h
      obtain ⟨hmap, hmem⟩ := collectSeeds_sound base supplied seeds rest hrest
      refine ⟨by simp [hmap], ?_⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact lookup_sound hobs
      · exact hmem p hp

/-- Assembled seed runs come from distinct declared seeds, keep them in order,
and each observation is supplied under the designated key with its seed. -/
theorem assembleSeeds_sound (base : RunKey) (supplied : List (KeyedObservation n classes))
    (seeds : List ℕ) (runs : List (ℕ × Observation n classes))
    (h : assembleSeeds base supplied seeds = some runs) :
    seeds.Nodup ∧ runs.map Prod.fst = seeds ∧
      ∀ p ∈ runs, ∃ x ∈ supplied, x.key = base.withSeed p.1 ∧ x.observation = p.2 := by
  unfold assembleSeeds at h
  split at h
  · rename_i hn
    exact ⟨hn, collectSeeds_sound base supplied seeds runs h⟩
  · cases h

/-- A declared seed list with a repeated seed is rejected. -/
theorem assembleSeeds_duplicate (base : RunKey) (supplied : List (KeyedObservation n classes))
    {seeds : List ℕ} (h : ¬ seeds.Nodup) : assembleSeeds base supplied seeds = none := by
  unfold assembleSeeds
  split
  · contradiction
  · rfl

/-- Seed assembly preserves the production premise: every collected run is
produced under the designated options with its own seed. -/
theorem assembleSeeds_produced (ctx : Context C σ ρ m N n classes) (o : Options)
    {supplied : List (KeyedObservation n classes)}
    (hsup : ∀ x ∈ supplied, x.key = ctx.key x.key.options ∧ ctx.ProducedBy x.key.options x.observation)
    {seeds : List ℕ} {runs : List (ℕ × Observation n classes)}
    (h : assembleSeeds (ctx.key o) supplied seeds = some runs) :
    ∀ p ∈ runs, ctx.ProducedBy { o with seed := p.1 } p.2 := by
  intro p hp
  obtain ⟨x, hx, hkey, hobs⟩ := (assembleSeeds_sound (ctx.key o) supplied seeds runs h).2.2 p hp
  obtain ⟨-, hprod⟩ := hsup x hx
  have ho : x.key.options = { o with seed := p.1 } := congrArg RunKey.options hkey
  rw [ho, hobs] at hprod
  exact hprod

/-- A supplied run whose key differs from the designated key in a field other
than the seed is never used by seed assembly. -/
theorem collectSeeds_ignores (base : RunKey) (x : KeyedObservation n classes)
    (supplied : List (KeyedObservation n classes)) (hx : ¬ x.key.SameExceptSeed base) :
    ∀ seeds : List ℕ, collectSeeds base (x :: supplied) seeds = collectSeeds base supplied seeds
  | [] => rfl
  | seed :: seeds => by
      have hne : x.key ≠ base.withSeed seed := by
        intro h
        apply hx
        rw [h]
        exact RunKey.withSeed_same base seed
      simp only [collectSeeds, lookup_cons_other x supplied hne, collectSeeds_ignores base x supplied hx seeds]

theorem assembleSeeds_ignores (base : RunKey) (x : KeyedObservation n classes)
    (supplied : List (KeyedObservation n classes)) (hx : ¬ x.key.SameExceptSeed base)
    (seeds : List ℕ) : assembleSeeds base (x :: supplied) seeds = assembleSeeds base supplied seeds := by
  unfold assembleSeeds
  rw [collectSeeds_ignores base x supplied hx seeds]

/-- A declared seed without a supplied run rejects the assembly. -/
theorem collectSeeds_missing (base : RunKey) (supplied : List (KeyedObservation n classes))
    (seeds : List ℕ) (seed : ℕ) (hs : seed ∈ seeds) (h : lookup supplied (base.withSeed seed) = none) :
    collectSeeds base supplied seeds = none := by
  induction seeds with
  | nil => cases hs
  | cons s seeds ih =>
      simp only [List.mem_cons] at hs
      simp only [collectSeeds, Option.bind_eq_bind]
      rcases hs with rfl | hs
      · rw [h]
        rfl
      · rw [ih hs]
        cases lookup supplied (base.withSeed s) <;> rfl

theorem assembleSeeds_missing (base : RunKey) (supplied : List (KeyedObservation n classes))
    (seeds : List ℕ) (seed : ℕ) (hs : seed ∈ seeds) (h : lookup supplied (base.withSeed seed) = none) :
    assembleSeeds base supplied seeds = none := by
  unfold assembleSeeds
  split
  · exact collectSeeds_missing base supplied seeds seed hs h
  · rfl

end AdamW.Execution
