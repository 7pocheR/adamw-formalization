import AdamW.ExperimentSelection
import AdamW.MatchedLossSelection
import AdamW.EmpiricalEndpointComparison
import AdamW.EmpiricalFirstCrossing
import AdamW.EmpiricalRoundedSlices
import AdamW.EmpiricalConfigurationRanks
import AdamW.EmpiricalRoundedCoordinates

/-!
# Record-to-experiment premise

Supplied experimental records are inputs: typed values of the record forms that
the existing importers consume, namely status-tagged tables of exact counts,
ranked predictions or loss observations, and original paired inputs whose
payloads are raw captures. Obtaining such values from serialized evidence is a
separate decoding obligation, checked in Lean where a decoder exists, and not
part of the premise. The checked functions of the empirical library compute
finite quantities from these values. This module states, as an ordinary
proposition used only as a theorem hypothesis, when such records are the
measurements of a designated experiment, and it transports the computed
quantities to that experiment.

A designated experiment is given by a description and a measurement function.
The description consists of the protocol fields that the records also declare:
the evaluation set, the checkpoint design (budget unit, chronological budgets,
eligible checkpoints, horizon, endpoint rule and declared conditions), the
parameter grid, the method and the coefficient convention, and, for loss and
original records, the declared batch sizes and the first epoch. The measurement
function assigns to every declared configuration and checkpoint the value that
the designated experiment measured there. It is a theorem parameter; this module
supplies no value of it.

Each typed premise asserts exactly three things: every declared entry has the
status tag `complete`, which is the importers' computed completeness check; the
declared protocol fields equal the designated ones (for prediction and loss
records the evaluation set, design, grid and batch sizes agree by their types,
and the method and the coefficient convention are equal); and the payload of
every declared entry is the designated measurement at that index. The generic
`SuppliesMeasurements` and the exact-count premise have no declared fields
beyond the declared index type. For concrete records the completeness check and
the declared-field equalities are computable facts about the supplied data, so
an instance theorem can discharge them by computation
(`suppliesMeasurements_iff_payloads_complete` separates the completeness check),
and its only remaining hypothesis is the payload identification. Conversely,
every complete record table satisfies the premise for the description and the
measurement function read off it (`supplies_extract` and the
`measures_of_complete` theorems), so the content of a premise instance lies
entirely in identifying those two parameters with the designated experiment. No
premise contains a comparison, minimizer, aggregation, correspondence between
released code and model, or conclusion. Rounded values belong to the original
record format: the premise identifies the supplied original words with the
designated experiment's words, and the checked importers compute the exact count
references and the signed discrepancies.

Under the premise, every quantity computed by the existing functions from the
records equals the same function of the designated measurements, so a
comparison verified on the records is the same comparison for the designated
experiment. The typed premises cover exact counts (`CountsMeasures`), per-example
predictions, loss observations and original paired captures.
`SuppliesMeasurements` and `table_minimizers_transport` are generic. Reported
aggregate rates may also be admitted directly, without reconstructing unavailable
per-example predictions or exact counts. Their measurement meanings and reading
intervals are represented by `AdamW.Execution.ReportedHolds`, with concrete
paper inputs in `ExecutionPaperInputs`. These are historical-observation
hypotheses about designated runs, not established execution results. This module's
concrete record instances do not themselves supply those reported aggregates.
When a selected minimum is admitted as an aggregate, its identification with that
minimum is part of the observation premise; recomputation from unavailable
individual cells is not proved.
-/

namespace AdamW.RecordPremise

open ExperimentComparisons ExperimentDesign ExperimentEndpoints ExperimentSelection MatchedLoss

section Tables

variable {ι α : Type*}

/-- The designated measurements written as complete status-tagged records. -/
def measuredEntries (measure : ι → α) : ι → ResultEntry α :=
  fun i => ⟨.complete, some (measure i)⟩

/-- The record-to-experiment premise on one declared index type: every declared
index carries a complete supplied record, and its payload is the designated
measurement at that index. -/
def SuppliesMeasurements (entries : ι → ResultEntry α) (measure : ι → α) : Prop :=
  ∀ i, (entries i).status = .complete ∧ (entries i).payload = some (measure i)

theorem suppliesMeasurements_iff (entries : ι → ResultEntry α) (measure : ι → α) :
    SuppliesMeasurements entries measure ↔ entries = measuredEntries measure := by
  constructor
  · intro premise
    funext i
    obtain ⟨hs, hp⟩ := premise i
    cases entry : entries i with
    | mk status payload =>
      rw [entry] at hs hp
      dsimp only at hs hp
      subst hs hp
      rfl
  · rintro rfl i
    exact ⟨rfl, rfl⟩

/-- Every measurement function has records satisfying the premise. -/
theorem measuredEntries_supplies (measure : ι → α) :
    SuppliesMeasurements (measuredEntries measure) measure :=
  fun _ => ⟨rfl, rfl⟩

/-- The records determine the measurement function that they are premised to carry. -/
theorem supplies_unique {entries : ι → ResultEntry α} {measure other : ι → α}
    (premise : SuppliesMeasurements entries measure)
    (otherPremise : SuppliesMeasurements entries other) : measure = other := by
  funext i
  exact Option.some.inj ((premise i).2.symm.trans (otherPremise i).2)

/-- A missing payload at one declared index excludes the premise for every
measurement function. -/
theorem not_supplies_of_missing {entries : ι → ResultEntry α} {measure : ι → α} (i : ι)
    (missing : (entries i).payload = none) : ¬ SuppliesMeasurements entries measure := by
  intro premise
  have supplied := (premise i).2
  rw [missing] at supplied
  cases supplied

/-- A failed, partial or missing status at one declared index excludes the
premise, even when a payload is present. -/
theorem not_supplies_of_status {entries : ι → ResultEntry α} {measure : ι → α} (i : ι)
    (incomplete : (entries i).status ≠ .complete) : ¬ SuppliesMeasurements entries measure :=
  fun premise => incomplete (premise i).1

/-- One supplied payload that differs from the designated measurement excludes
the premise. -/
theorem not_supplies_of_payload {entries : ι → ResultEntry α} {measure : ι → α} (i : ι)
    {value : α} (supplied : (entries i).payload = some value) (differs : value ≠ measure i) :
    ¬ SuppliesMeasurements entries measure :=
  fun premise => differs (Option.some.inj (supplied.symm.trans (premise i).2))

variable [Fintype ι]

/-- The premise entails acceptance of the complete declared table. -/
theorem complete_of_supplies {entries : ι → ResultEntry α} {measure : ι → α}
    (premise : SuppliesMeasurements entries measure) : complete entries = true :=
  (complete_iff_all_present entries).mpr fun i => ⟨(premise i).1, measure i, (premise i).2⟩

/-- The values extracted by the existing importer are the designated measurements. -/
theorem extract_eq_of_supplies {entries : ι → ResultEntry α} {measure : ι → α}
    (premise : SuppliesMeasurements entries measure) (h : complete entries = true) :
    extract entries h = measure := by
  funext i
  exact Option.some.inj ((extract_preserves entries h i).2.symm.trans (premise i).2)

/-- For any rational score of the payloads, the minimizer set over a declared
eligible subset, with every tie, and its minimum are those of the designated
measurements. -/
theorem table_minimizers_transport {entries : ι → ResultEntry α} {measure : ι → α}
    (premise : SuppliesMeasurements entries measure) (h : complete entries = true)
    (eligible : Finset ι) (score : α → ℚ) :
    minimizers eligible (fun i => score (extract entries h i)) =
        minimizers eligible (fun i => score (measure i)) ∧
      minimumValue eligible (fun i => score (extract entries h i)) =
        minimumValue eligible (fun i => score (measure i)) := by
  rw [extract_eq_of_supplies premise h]
  exact ⟨rfl, rfl⟩

/-- Exact-count records: each extracted rate is the designated rate, and the
minimizer set, its minimum and relative improvement between two indices are the
designated ones. -/
theorem counts_transport {entries : ι → ResultEntry ClassificationCounts}
    {measure : ι → ClassificationCounts} (premise : SuppliesMeasurements entries measure)
    (h : complete entries = true) (metric : ClassificationMetric) (eligible : Finset ι) :
    (∀ i, (extract entries h i).rate metric = (measure i).rate metric) ∧
      minimizers eligible (fun i => (extract entries h i).rate metric) =
        minimizers eligible (fun i => (measure i).rate metric) ∧
      minimumValue eligible (fun i => (extract entries h i).rate metric) =
        minimumValue eligible (fun i => (measure i).rate metric) ∧
      ∀ i j, relativeImprovement ((extract entries h i).rate metric)
          ((extract entries h j).rate metric) =
        relativeImprovement ((measure i).rate metric) ((measure j).rate metric) := by
  rw [extract_eq_of_supplies premise h]
  exact ⟨fun _ => rfl, rfl, rfl, fun _ _ => rfl⟩

end Tables

section Curves

variable {n classes k : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {plan : CheckpointPlan unit k}

/-- Single-curve records: the curve built by the existing importer is the curve
of designated predictions, so its first crossings, earliest-budget ties and
selected reports are the designated ones. -/
theorem curve_transport {entries : Fin k → ResultEntry (RankedPredictions n classes)}
    {measure : Fin k → RankedPredictions n classes}
    (premise : SuppliesMeasurements entries measure) (h : complete entries = true) :
    Curve.ofEntries (s := s) (plan := plan) entries h = ⟨measure⟩ ∧
      ∀ (metric : ClassificationMetric) (target : ℚ),
        (Curve.ofEntries (s := s) (plan := plan) entries h).firstCrossing metric target =
            (⟨measure⟩ : Curve s plan).firstCrossing metric target ∧
          (Curve.ofEntries (s := s) (plan := plan) entries h).firstBudgetCrossings metric target =
            (⟨measure⟩ : Curve s plan).firstBudgetCrossings metric target ∧
          (Curve.ofEntries (s := s) (plan := plan) entries h).selectedReport metric metric =
            (⟨measure⟩ : Curve s plan).selectedReport metric metric := by
  have curve : Curve.ofEntries (s := s) (plan := plan) entries h = ⟨measure⟩ := by
    unfold Curve.ofEntries
    rw [extract_eq_of_supplies premise h]
  refine ⟨curve, fun metric target => ?_⟩
  rw [curve]
  exact ⟨rfl, rfl, rfl⟩

end Curves

section Predictions

variable {n classes k r d : ℕ} {unit : BudgetUnit}

/-- Designated experiment description for prediction measurements. The
evaluation set, the checkpoint design and the parameter grid are the type
indices; the method and the coefficient convention are the fields. -/
structure PredictionDesignation (s : EvaluationSet n classes) (design : Design unit k)
    (grid : ParameterGrid r d) where
  method : Method
  convention : CoefficientConvention

/-- Supplied prediction records over the declared evaluation set, design and
grid: the declared method and coefficient convention, and one status-tagged
entry for every learning-rate index, decay index and chronological checkpoint,
including checkpoints that are ineligible for selection. -/
structure PredictionRecords (s : EvaluationSet n classes) (design : Design unit k)
    (grid : ParameterGrid r d) where
  method : Method
  convention : CoefficientConvention
  entries : (Fin r × Fin d × Fin k) → ResultEntry (RankedPredictions n classes)

variable {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d}

/-- The record-to-experiment premise for prediction records: the records declare
the designated method and coefficient convention, and every declared entry is
complete with the designated predictions as payload. -/
structure PredictionRecords.Measures (records : PredictionRecords s design grid)
    (designation : PredictionDesignation s design grid)
    (measure : Fin r × Fin d × Fin k → RankedPredictions n classes) : Prop where
  method : records.method = designation.method
  convention : records.convention = designation.convention
  supplies : SuppliesMeasurements records.entries measure

namespace PredictionDesignation

/-- The designated experiment: its curves are the designated predictions. -/
def experiment (designation : PredictionDesignation s design grid)
    (measure : Fin r × Fin d × Fin k → RankedPredictions n classes) : Experiment s design grid :=
  ⟨designation.method, designation.convention, fun a b => ⟨fun i => measure (a, b, i)⟩⟩

/-- The designated measurements written as prediction records. -/
def records (designation : PredictionDesignation s design grid)
    (measure : Fin r × Fin d × Fin k → RankedPredictions n classes) :
    PredictionRecords s design grid :=
  ⟨designation.method, designation.convention, measuredEntries measure⟩

theorem records_measures (designation : PredictionDesignation s design grid)
    (measure : Fin r × Fin d × Fin k → RankedPredictions n classes) :
    (designation.records measure).Measures designation measure :=
  ⟨rfl, rfl, measuredEntries_supplies measure⟩

end PredictionDesignation

namespace PredictionRecords

/-- The experiment built by the existing importer from complete records. -/
def experiment (records : PredictionRecords s design grid)
    (h : complete records.entries = true) : Experiment s design grid :=
  Experiment.ofEntries records.method records.convention records.entries h

theorem measures_iff (records : PredictionRecords s design grid)
    (designation : PredictionDesignation s design grid)
    (measure : Fin r × Fin d × Fin k → RankedPredictions n classes) :
    records.Measures designation measure ↔ records = designation.records measure := by
  cases records with
  | mk method convention entries =>
    constructor
    · rintro ⟨hm, hc, hs⟩
      dsimp only at hm hc hs
      rw [suppliesMeasurements_iff] at hs
      subst hm hc hs
      rfl
    · intro same
      rw [same]
      exact designation.records_measures measure

theorem complete_of_measures {records : PredictionRecords s design grid}
    {designation : PredictionDesignation s design grid}
    {measure : Fin r × Fin d × Fin k → RankedPredictions n classes}
    (premise : records.Measures designation measure) : complete records.entries = true :=
  complete_of_supplies premise.supplies

/-- Core identification: the imported experiment is the designated experiment. -/
theorem experiment_eq {records : PredictionRecords s design grid}
    {designation : PredictionDesignation s design grid}
    {measure : Fin r × Fin d × Fin k → RankedPredictions n classes}
    (premise : records.Measures designation measure) (h : complete records.entries = true) :
    records.experiment h = designation.experiment measure := by
  unfold PredictionRecords.experiment Experiment.ofEntries PredictionDesignation.experiment
  rw [premise.method, premise.convention, extract_eq_of_supplies premise.supplies h]

end PredictionRecords

open PredictionRecords (experiment_eq)

variable {records : PredictionRecords s design grid}
  {designation : PredictionDesignation s design grid}
  {measure : Fin r × Fin d × Fin k → RankedPredictions n classes}

/-- Selected surfaces of the imported and the designated experiment coincide. -/
theorem surface_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (eligible : design.plan.eligible.Nonempty) :
    (records.experiment h).surface eligible = (designation.experiment measure).surface eligible := by
  rw [experiment_eq premise h]

/-- Best-value summaries of one experiment, from which the order of best errors
across separately designated experiments is read, are the designated ones, and
so are selected-grid summaries with separate configuration and reporting
metrics. -/
theorem bestSummary_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (metric : ClassificationMetric) :
    (records.experiment h).bestSummary metric = (designation.experiment measure).bestSummary metric ∧
      ∀ (eligible : design.plan.eligible.Nonempty) (cm rm : ClassificationMetric),
        selectedGridSummary (records.experiment h) eligible cm rm =
          selectedGridSummary (designation.experiment measure) eligible cm rm := by
  rw [experiment_eq premise h]
  exact ⟨rfl, fun _ _ _ => rfl⟩

/-- Full-grid minimizer sets with every tie, and the grid minimum, are the
designated ones; membership means minimizing the checked designated error at
each cell's selected checkpoint. -/
theorem gridMinimizers_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (eligible : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) :
    ((records.experiment h).surface eligible).gridMinimizers metric =
        ((designation.experiment measure).surface eligible).gridMinimizers metric ∧
      ((records.experiment h).surface eligible).gridMinimum metric =
        ((designation.experiment measure).surface eligible).gridMinimum metric ∧
      ∀ cell : Fin r × Fin d,
        cell ∈ ((designation.experiment measure).surface eligible).gridMinimizers metric ↔
          IsMinimizer Finset.univ (fun c : Fin r × Fin d => (checkedCounts s
            (measure (c.1, c.2, (designation.experiment measure).checkpoint eligible c.1 c.2))).rate
              metric) cell := by
  rw [experiment_eq premise h]
  exact ⟨rfl, rfl, fun cell => mem_minimizers_iff _ _ cell⟩

/-- Slice minimizer sets in both coordinate directions, their minima, common
minimizing decays, minimizing coefficients and excess errors are the designated
ones. -/
theorem slices_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (eligible : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) :
    (∀ a, ((records.experiment h).surface eligible).sliceMinimizers metric a =
        ((designation.experiment measure).surface eligible).sliceMinimizers metric a) ∧
      (∀ a, ((records.experiment h).surface eligible).sliceMinimum metric a =
        ((designation.experiment measure).surface eligible).sliceMinimum metric a) ∧
      (∀ b, learningRateMinimizers ((records.experiment h).surface eligible) metric b =
        learningRateMinimizers ((designation.experiment measure).surface eligible) metric b) ∧
      (∀ b, learningRateMinimum ((records.experiment h).surface eligible) metric b =
        learningRateMinimum ((designation.experiment measure).surface eligible) metric b) ∧
      ((records.experiment h).surface eligible).commonMinimizers metric =
        ((designation.experiment measure).surface eligible).commonMinimizers metric ∧
      (∀ a, ((records.experiment h).surface eligible).minimizingDecays metric a =
        ((designation.experiment measure).surface eligible).minimizingDecays metric a) ∧
      (∀ (positive : 0 < d) a b,
        ((records.experiment h).surface eligible).sliceExcess metric positive a b =
          ((designation.experiment measure).surface eligible).sliceExcess metric positive a b) ∧
      (∀ (positive : 0 < r) a b,
        learningRateExcess ((records.experiment h).surface eligible) metric positive a b =
          learningRateExcess ((designation.experiment measure).surface eligible) metric
            positive a b) := by
  rw [experiment_eq premise h]
  exact ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl,
    fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Coordinate alternatives over declared domains: the query, its check and its
improving joint pairs are the designated ones. A successful full-domain check on
the records gives the full-axis consequences for the designated experiment. -/
theorem coordinateQuery_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (eligible : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
    (a₀ : Fin r) (d₀ : Fin d) :
    coordinateQuery (records.experiment h) eligible metric A D a₀ d₀ =
        coordinateQuery (designation.experiment measure) eligible metric A D a₀ d₀ ∧
      ((coordinateQuery (records.experiment h) eligible metric Finset.univ Finset.univ a₀ d₀).check =
          true →
        learningRateMinimizers ((designation.experiment measure).surface eligible) metric d₀ =
            {a₀} ∧
          ((designation.experiment measure).surface eligible).sliceMinimizers metric a₀ = {d₀} ∧
          (a₀, d₀) ∉ ((designation.experiment measure).surface eligible).gridMinimizers metric) := by
  rw [experiment_eq premise h]
  exact ⟨rfl, fun checked => CoordinateQuery.full_grid_consequences
    (coordinateQuery (designation.experiment measure) eligible metric Finset.univ Finset.univ a₀ d₀)
    checked rfl rfl⟩

/-- Checkpoint curves, and therefore first crossings, earliest-budget ties and
selected checkpoints, are the designated ones; each checked rate is the rate of
the designated predictions. -/
theorem curves_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (a : Fin r) (b : Fin d)
    (metric : ClassificationMetric) (target : ℚ) :
    (records.experiment h).curves a b = (designation.experiment measure).curves a b ∧
      ((records.experiment h).curves a b).firstCrossing metric target =
        ((designation.experiment measure).curves a b).firstCrossing metric target ∧
      ((records.experiment h).curves a b).firstBudgetCrossings metric target =
        ((designation.experiment measure).curves a b).firstBudgetCrossings metric target ∧
      ∀ i, ((records.experiment h).curves a b).rate metric i =
        (checkedCounts s (measure (a, b, i))).rate metric := by
  rw [experiment_eq premise h]
  exact ⟨rfl, rfl, rfl, fun _ => rfl⟩

/-- Coefficient conversion uses only the declared convention and grid
coordinate, which the premise identifies with the designated ones. -/
theorem effectiveCoefficientAt_transport (premise : records.Measures designation measure)
    (h : complete records.entries = true) (b : Fin d) (batches period : ℝ)
    (hb : 0 < batches) (hp : 0 < period) :
    effectiveCoefficientAt (records.experiment h) b batches period hb hp =
      effectiveCoefficient designation.convention (grid.decay b) batches period hb hp := by
  rw [experiment_eq premise h]
  rfl

end Predictions

section PredictionPairs

variable {n classes kB rB dB kC rC dC : ℕ} {uB uC : BudgetUnit}
  {s : EvaluationSet n classes} {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}
  {recordsB : PredictionRecords s designB gridB} {recordsC : PredictionRecords s designC gridC}
  {designationB : PredictionDesignation s designB gridB}
  {designationC : PredictionDesignation s designC gridC}
  {measureB : Fin rB × Fin dB × Fin kB → RankedPredictions n classes}
  {measureC : Fin rC × Fin dC × Fin kC → RankedPredictions n classes}

open PredictionRecords (experiment_eq)

/-- Best-value endpoint comparison of independently minimized grids. -/
theorem bestComparison_transport (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (metric : ClassificationMetric) :
    bestComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
      bestComparison metric (designationB.experiment measureB) (designationC.experiment measureC) := by
  rw [experiment_eq premiseB hB, experiment_eq premiseC hC]

/-- A comparison verified on the records with a negative difference is the
designated comparison, and every pair of tied minimizing cells shows observed
improvement of the designated predictions at their selected checkpoints. -/
theorem bestComparison_observed (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (metric : ClassificationMetric) {result : BestComparison rB dB kB rC dC kC}
    (computed : bestComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
      some result)
    (negative : result.difference < 0) :
    bestComparison metric (designationB.experiment measureB) (designationC.experiment measureC) =
        some result ∧
      ∀ ib ∈ result.baseline.witnesses, ∀ ic ∈ result.candidate.witnesses,
        ObservedImprovement metric s
          (measureB (ib.1, ib.2, (result.baseline.endpoints ib).checkpoint))
          (measureC (ic.1, ic.2, (result.candidate.endpoints ic).checkpoint)) := by
  have designated :=
    (bestComparison_transport premiseB premiseC hB hC metric).symm.trans computed
  refine ⟨designated, ?_⟩
  obtain ⟨eB, eC, vB, vC, hvB, hvC, rfl⟩ := bestComparison_computed metric _ _ designated
  intro ib hib ic hic
  exact (best_difference_observed_iff metric _ _ eB eC hvB hvC hib hic).mp negative

/-- Relative improvement of the best values: a relative value computed on the
records is the designated relative improvement of the two designated grid
minima, with a positive designated baseline. -/
theorem bestComparison_relative (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (metric : ClassificationMetric) {result : BestComparison rB dB kB rC dC kC}
    (computed : bestComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
      some result)
    {x : ℚ} (relative : result.relative = some x) :
    bestComparison metric (designationB.experiment measureB) (designationC.experiment measureC) =
        some result ∧
      (∃ (eB : designB.plan.eligible.Nonempty) (eC : designC.plan.eligible.Nonempty),
        ((designationB.experiment measureB).surface eB).gridMinimum metric =
            some result.baseline.minimumRate ∧
          ((designationC.experiment measureC).surface eC).gridMinimum metric =
            some result.candidate.minimumRate) ∧
      0 < result.baseline.minimumRate ∧
      relativeImprovement result.baseline.minimumRate result.candidate.minimumRate = x ∧
      (0 < x ↔ result.candidate.minimumRate < result.baseline.minimumRate) := by
  have designated :=
    (bestComparison_transport premiseB premiseC hB hC metric).symm.trans computed
  refine ⟨designated, ?_⟩
  obtain ⟨eB, eC, vB, vC, hvB, hvC, rfl⟩ := bestComparison_computed metric _ _ designated
  obtain ⟨positive, value⟩ := (compareSummaries_relative _ _ x).mp relative
  exact ⟨⟨eB, eC, hvB, hvC⟩, positive, value, compareSummaries_relative_pos _ _ relative⟩

/-- Horizon-checked, policy-checked and final-horizon endpoint comparisons. -/
theorem protocolComparisons_transport (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (metric : ClassificationMetric) :
    sameHorizonComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
        sameHorizonComparison metric (designationB.experiment measureB)
          (designationC.experiment measureC) ∧
      samePolicyComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
        samePolicyComparison metric (designationB.experiment measureB)
          (designationC.experiment measureC) ∧
      finalHorizonComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
        finalHorizonComparison metric (designationB.experiment measureB)
          (designationC.experiment measureC) := by
  rw [experiment_eq premiseB hB, experiment_eq premiseC hC]
  exact ⟨rfl, rfl, rfl⟩

/-- Selected-configuration comparison with separate configuration and reporting
metrics. A negative reported difference for one retained pair is observed
improvement of the designated predictions at both selected checkpoints. -/
theorem selectedComparison_transport (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (cmB cmC rm : ClassificationMetric) :
    selectedComparison (recordsB.experiment hB) (recordsC.experiment hC) cmB cmC rm =
        selectedComparison (designationB.experiment measureB) (designationC.experiment measureC)
          cmB cmC rm ∧
      ∀ result : SelectedComparison s kB rB dB kC rC dC,
        selectedComparison (recordsB.experiment hB) (recordsC.experiment hC) cmB cmC rm =
            some result →
        ∀ p : {p // p ∈ result.pairs}, (result.reports p).difference < 0 →
          ObservedImprovement rm s
            (measureB (p.val.1.1, p.val.1.2, (result.reports p).baseline.checkpoint))
            (measureC (p.val.2.1, p.val.2.2, (result.reports p).candidate.checkpoint)) := by
  rw [experiment_eq premiseB hB, experiment_eq premiseC hC]
  refine ⟨rfl, fun result accepted p negative => ?_⟩
  exact (selectedComparison_observed _ _ cmB cmC rm accepted p negative).2.2

end PredictionPairs

section PredictionSameDesign

variable {n classes k rB dB rC dC : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}
  {recordsB : PredictionRecords s design gridB} {recordsC : PredictionRecords s design gridC}
  {designationB : PredictionDesignation s design gridB}
  {designationC : PredictionDesignation s design gridC}
  {measureB : Fin rB × Fin dB × Fin k → RankedPredictions n classes}
  {measureC : Fin rC × Fin dC × Fin k → RankedPredictions n classes}

open PredictionRecords (experiment_eq)

/-- Same-budget comparison under a common design: a negative difference verified
on the records gives, for every pair of tied minimizing cells, equal selected
budgets and observed improvement of the designated predictions. -/
theorem sameBudgetComparison_observed_transport
    (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    (hB : complete recordsB.entries = true) (hC : complete recordsC.entries = true)
    (metric : ClassificationMetric) {result : BestComparison rB dB k rC dC k}
    (computed : sameBudgetComparison metric (recordsB.experiment hB) (recordsC.experiment hC) =
      some result)
    (negative : result.difference < 0) :
    sameBudgetComparison metric (designationB.experiment measureB)
        (designationC.experiment measureC) = some result ∧
      ∀ ib ∈ result.baseline.witnesses, ∀ ic ∈ result.candidate.witnesses,
        (result.baseline.endpoints ib).budget = (result.candidate.endpoints ic).budget ∧
          ObservedImprovement metric s
            (measureB (ib.1, ib.2, (result.baseline.endpoints ib).checkpoint))
            (measureC (ic.1, ic.2, (result.candidate.endpoints ic).checkpoint)) := by
  have designated : sameBudgetComparison metric (designationB.experiment measureB)
      (designationC.experiment measureC) = some result := by
    rw [← experiment_eq premiseB hB, ← experiment_eq premiseC hC]
    exact computed
  refine ⟨designated, ?_⟩
  obtain ⟨_, _, _, _, all⟩ := sameBudgetComparison_observed metric _ _ designated negative
  intro ib hib ic hic
  obtain ⟨_, _, _, _, _, _, equal, _, _, _, _, observed⟩ := all ib hib ic hic
  exact ⟨equal, observed⟩

end PredictionSameDesign

/-- The designated loss observations list exactly the declared positive batch
sizes. The existing importer checks this property of the measurements; it is not
part of the premise. -/
def Conforming {n classes r d k : ℕ} (batchSizes : ObservationIndex r d k → List ℕ)
    (measure : ObservationIndex r d k → CheckpointObservation n classes) : Prop :=
  ∀ i, (measure i).batches.map BatchLoss.examples = batchSizes i ∧ validBatches (measure i).batches

section Loss

variable {n classes k r d : ℕ} {unit : BudgetUnit}

/-- Designated experiment description for paired loss and prediction
measurements; the declared batch sizes are a type index. -/
structure LossDesignation (s : EvaluationSet n classes) (design : Design unit k)
    (grid : ParameterGrid r d) (batchSizes : ObservationIndex r d k → List ℕ) where
  method : Method
  convention : CoefficientConvention

/-- Supplied loss records: the declared method and coefficient convention, and
one status-tagged observation of supplied batch losses and predictions for every
declared configuration and checkpoint. -/
structure LossRecords (s : EvaluationSet n classes) (design : Design unit k)
    (grid : ParameterGrid r d) (batchSizes : ObservationIndex r d k → List ℕ) where
  method : Method
  convention : CoefficientConvention
  entries : ObservationIndex r d k → ResultEntry (CheckpointObservation n classes)

variable {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d}
  {batchSizes : ObservationIndex r d k → List ℕ}

/-- The record-to-experiment premise for loss records. -/
structure LossRecords.Measures (records : LossRecords s design grid batchSizes)
    (designation : LossDesignation s design grid batchSizes)
    (measure : ObservationIndex r d k → CheckpointObservation n classes) : Prop where
  method : records.method = designation.method
  convention : records.convention = designation.convention
  supplies : SuppliesMeasurements records.entries measure

namespace LossDesignation

/-- The designated loss experiment, defined when the designated observations
conform to the declared batch sizes. -/
def experiment (designation : LossDesignation s design grid batchSizes)
    (measure : ObservationIndex r d k → CheckpointObservation n classes)
    (conforming : Conforming batchSizes measure) : LossExperiment s design grid batchSizes :=
  ⟨designation.method, designation.convention, measure, fun i => (conforming i).1,
    fun i => (conforming i).2⟩

/-- The designated measurements written as loss records. -/
def records (designation : LossDesignation s design grid batchSizes)
    (measure : ObservationIndex r d k → CheckpointObservation n classes) :
    LossRecords s design grid batchSizes :=
  ⟨designation.method, designation.convention, measuredEntries measure⟩

theorem records_measures (designation : LossDesignation s design grid batchSizes)
    (measure : ObservationIndex r d k → CheckpointObservation n classes) :
    (designation.records measure).Measures designation measure :=
  ⟨rfl, rfl, measuredEntries_supplies measure⟩

end LossDesignation

namespace LossRecords

/-- The existing importer applied to the records. -/
def imported (records : LossRecords s design grid batchSizes) :
    Option (LossExperiment s design grid batchSizes) :=
  LossExperiment.importEntries records.method records.convention records.entries

theorem measures_iff (records : LossRecords s design grid batchSizes)
    (designation : LossDesignation s design grid batchSizes)
    (measure : ObservationIndex r d k → CheckpointObservation n classes) :
    records.Measures designation measure ↔ records = designation.records measure := by
  cases records with
  | mk method convention entries =>
    constructor
    · rintro ⟨hm, hc, hs⟩
      dsimp only at hm hc hs
      rw [suppliesMeasurements_iff] at hs
      subst hm hc hs
      rfl
    · intro same
      rw [same]
      exact designation.records_measures measure

/-- Under the premise, the importer succeeds exactly when the designated
observations conform to the declared batch sizes, and then returns the
designated loss experiment. -/
theorem imported_eq_some_iff {records : LossRecords s design grid batchSizes}
    {designation : LossDesignation s design grid batchSizes}
    {measure : ObservationIndex r d k → CheckpointObservation n classes}
    (premise : records.Measures designation measure)
    (e : LossExperiment s design grid batchSizes) :
    records.imported = some e ↔
      ∃ conforming : Conforming batchSizes measure, designation.experiment measure conforming = e := by
  obtain rfl := (measures_iff records designation measure).mp premise
  constructor
  · intro accepted
    obtain ⟨h, rfl⟩ := (LossExperiment.importEntries_eq_some_iff _ _ _ _).mp accepted
    have conforming : Conforming batchSizes measure := by
      intro i
      obtain ⟨_, observation, payload, sizes, valid⟩ := (acceptsEntries_iff _).mp h i
      have same : observation = measure i := (Option.some.inj payload).symm
      subst same
      exact ⟨sizes, valid⟩
    exact ⟨conforming, rfl⟩
  · rintro ⟨conforming, rfl⟩
    have h : acceptsEntries batchSizes (measuredEntries measure) = true :=
      (acceptsEntries_iff _).mpr fun i => ⟨rfl, measure i, rfl, conforming i⟩
    exact (LossExperiment.importEntries_eq_some_iff _ _ _ _).mpr ⟨h, rfl⟩

theorem imported_eq_none_iff {records : LossRecords s design grid batchSizes}
    {designation : LossDesignation s design grid batchSizes}
    {measure : ObservationIndex r d k → CheckpointObservation n classes}
    (premise : records.Measures designation measure) :
    records.imported = none ↔ ¬ Conforming batchSizes measure := by
  constructor
  · intro rejected conforming
    have accepted := (imported_eq_some_iff premise (designation.experiment measure conforming)).mpr
      ⟨conforming, rfl⟩
    rw [rejected] at accepted
    cases accepted
  · intro notConforming
    cases result : records.imported with
    | none => rfl
    | some e =>
      obtain ⟨conforming, _⟩ := (imported_eq_some_iff premise e).mp result
      exact absurd conforming notConforming

end LossRecords

end Loss

section LossPairs

variable {n classes kB rB dB kC rC dC : ℕ} {uB uC : BudgetUnit}
  {s : EvaluationSet n classes} {designB : Design uB kB} {designC : Design uC kC}
  {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}
  {sizesB : ObservationIndex rB dB kB → List ℕ} {sizesC : ObservationIndex rC dC kC → List ℕ}
  {recordsB : LossRecords s designB gridB sizesB} {recordsC : LossRecords s designC gridC sizesC}
  {designationB : LossDesignation s designB gridB sizesB}
  {designationC : LossDesignation s designC gridC sizesC}
  {measureB : ObservationIndex rB dB kB → CheckpointObservation n classes}
  {measureC : ObservationIndex rC dC kC → CheckpointObservation n classes}

/-- Matched-loss query on the selected configurations of two imported loss
experiments: the matching pairs, the complete comparison result and every pair
report are those of the designated loss experiments, whose losses are the
batch-weighted means of the designated batch losses. -/
theorem matchedPairs_transport (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    {eB : LossExperiment s designB gridB sizesB} {eC : LossExperiment s designC gridC sizesC}
    (importedB : recordsB.imported = some eB) (importedC : recordsC.imported = some eC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty)
    (cmB cmC metric : ClassificationMetric) (tolerance : ℚ) (nonnegative : 0 ≤ tolerance) :
    ∃ (conformingB : Conforming sizesB measureB) (conformingC : Conforming sizesC measureC),
      eB = designationB.experiment measureB conformingB ∧
      eC = designationC.experiment measureC conformingC ∧
      matchedPairs (selectedSide eB hB cmB) (selectedSide eC hC cmC) tolerance =
        matchedPairs (selectedSide (designationB.experiment measureB conformingB) hB cmB)
          (selectedSide (designationC.experiment measureC conformingC) hC cmC) tolerance ∧
      compareLoss (selectedSide eB hB cmB) (selectedSide eC hC cmC) metric tolerance nonnegative =
        compareLoss (selectedSide (designationB.experiment measureB conformingB) hB cmB)
          (selectedSide (designationC.experiment measureC conformingC) hC cmC) metric tolerance
          nonnegative ∧
      (∀ i, meanLoss (measureB i).batches =
        some ((designationB.experiment measureB conformingB).loss i)) ∧
      (∀ i, meanLoss (measureC i).batches =
        some ((designationC.experiment measureC conformingC).loss i)) := by
  obtain ⟨conformingB, rfl⟩ := (LossRecords.imported_eq_some_iff premiseB eB).mp importedB
  obtain ⟨conformingC, rfl⟩ := (LossRecords.imported_eq_some_iff premiseC eC).mp importedC
  exact ⟨conformingB, conformingC, rfl, rfl, rfl, rfl,
    fun i => LossExperiment.loss_eq_meanLoss (designationB.experiment measureB conformingB) i,
    fun i => LossExperiment.loss_eq_meanLoss (designationC.experiment measureC conformingC) i⟩

/-- Pair reports of the matched-loss query: a negative test difference is
observed improvement of the designated predictions at the paired observations,
and both reported losses are batch-weighted means of the designated batch
losses. -/
theorem pairReport_transport (premiseB : recordsB.Measures designationB measureB)
    (premiseC : recordsC.Measures designationC measureC)
    {eB : LossExperiment s designB gridB sizesB} {eC : LossExperiment s designC gridC sizesC}
    (importedB : recordsB.imported = some eB) (importedC : recordsC.imported = some eC)
    (hB : designB.plan.eligible.Nonempty) (hC : designC.plan.eligible.Nonempty)
    (cmB cmC metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    ((pairReport (selectedSide eB hB cmB) (selectedSide eC hC cmC) metric pair).testDifference < 0 ↔
        ObservedImprovement metric s (measureB pair.1).predictions (measureC pair.2).predictions) ∧
      meanLoss (measureB pair.1).batches =
        some (pairReport (selectedSide eB hB cmB) (selectedSide eC hC cmC) metric pair).baselineLoss ∧
      meanLoss (measureC pair.2).batches =
        some (pairReport (selectedSide eB hB cmB) (selectedSide eC hC cmC) metric pair).candidateLoss := by
  obtain ⟨conformingB, rfl⟩ := (LossRecords.imported_eq_some_iff premiseB eB).mp importedB
  obtain ⟨conformingC, rfl⟩ := (LossRecords.imported_eq_some_iff premiseC eC).mp importedC
  obtain ⟨lossB, lossC, _, _⟩ := pairReport_observations
    (selectedSide (designationB.experiment measureB conformingB) hB cmB)
    (selectedSide (designationC.experiment measureC conformingC) hC cmC) metric pair
  exact ⟨testDifference_neg_iff _ _ metric pair, lossB, lossC⟩

end LossPairs

section Original

open EmpiricalPairedComparison (Input)
open EmpiricalLossExperiment (RawObservation)

variable {n classes : ℕ}

/-- Designated experiment description for original paired captures: the first
epoch, checkpoint design, grid, declared training batch sizes, method and
coefficient convention, over the declared evaluation set. -/
structure OriginalDesignation (expected : EvaluationSet n classes)
    (r d k trainBatches testBatches : ℕ) where
  startEpoch : ℕ
  design : Design .epochs k
  grid : ParameterGrid r d
  sizes : ObservationIndex r d k → Fin trainBatches → ℕ
  method : Method
  convention : CoefficientConvention

variable {r d k trainBatches testBatches : ℕ} {expected : EvaluationSet n classes}

/-- The designated captures written as an original input. -/
def OriginalDesignation.input
    (designation : OriginalDesignation expected r d k trainBatches testBatches)
    (measure : ObservationIndex r d k → RawObservation trainBatches testBatches) :
    Input expected r d k trainBatches testBatches :=
  ⟨designation.startEpoch, designation.design, designation.grid, designation.sizes,
    designation.method, designation.convention, measuredEntries measure⟩

/-- The record-to-experiment premise for original paired inputs: every declared
field is the designated one, and every declared entry is complete with the
designated original capture as payload, including its training batch words,
loss words, test tensors and rounded metric words. -/
structure OriginalMeasures (input : Input expected r d k trainBatches testBatches)
    (designation : OriginalDesignation expected r d k trainBatches testBatches)
    (measure : ObservationIndex r d k → RawObservation trainBatches testBatches) : Prop where
  startEpoch : input.startEpoch = designation.startEpoch
  design : input.design = designation.design
  grid : input.grid = designation.grid
  sizes : input.sizes = designation.sizes
  method : input.method = designation.method
  convention : input.convention = designation.convention
  supplies : SuppliesMeasurements input.entries measure

theorem OriginalDesignation.input_measures
    (designation : OriginalDesignation expected r d k trainBatches testBatches)
    (measure : ObservationIndex r d k → RawObservation trainBatches testBatches) :
    OriginalMeasures (designation.input measure) designation measure :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, measuredEntries_supplies measure⟩

theorem originalMeasures_iff (input : Input expected r d k trainBatches testBatches)
    (designation : OriginalDesignation expected r d k trainBatches testBatches)
    (measure : ObservationIndex r d k → RawObservation trainBatches testBatches) :
    OriginalMeasures input designation measure ↔ input = designation.input measure := by
  cases input with
  | mk startEpoch design grid sizes method convention entries =>
    constructor
    · rintro ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩
      dsimp only at h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rw [suppliesMeasurements_iff] at h₇
      subst h₁ h₂ h₃ h₄ h₅ h₆ h₇
      rfl
    · intro same
      rw [same]
      exact designation.input_measures measure

variable {input : Input expected r d k trainBatches testBatches}
  {designation : OriginalDesignation expected r d k trainBatches testBatches}
  {measure : ObservationIndex r d k → RawObservation trainBatches testBatches}

/-- Every supplied original payload is the designated capture. -/
theorem original_payload (premise : OriginalMeasures input designation measure)
    (i : ObservationIndex r d k) {raw : RawObservation trainBatches testBatches}
    (payload : (input.entries i).payload = some raw) : raw = measure i :=
  Option.some.inj (payload.symm.trans (premise.supplies i).2)

/-- Any quantity computed from the original input is the same quantity of the
designated input. -/
theorem original_transport {β : Type*} (F : Input expected r d k trainBatches testBatches → β)
    (premise : OriginalMeasures input designation measure) :
    F input = F (designation.input measure) := by
  rw [(originalMeasures_iff input designation measure).mp premise]

/-- The accepted paired selection projects the designated captures: each
retained test metric and training loss carries the designated original word and
its decoded value, and each exact count reference is computed from the
predictions in that same designated capture. -/
theorem selected_designated (premise : OriginalMeasures input designation measure)
    {selected : EmpiricalPairedSelection.Selected expected input.design input.grid input.sizes}
    (accepted : input.select = some selected) (i : ObservationIndex r d k)
    (metric : ClassificationMetric) :
    EmpiricalLossExperiment.projectObservation expected i.1.val i.2.1.val
        (designation.startEpoch + i.2.2.val) (designation.sizes i) (measure i) =
        some (selected.pairs i) ∧
      ((selected.pairs i).test.metric metric).originalWord = (measure i).test.final metric ∧
      BinaryFloat.toRat ((measure i).test.final metric) =
        some ((selected.pairs i).test.metric metric).value ∧
      ((selected.pairs i).test.metric metric).exact =
        100 * (checkedCounts expected (selected.pairs i).test.predictions).rate metric ∧
      ((selected.pairs i).test.metric metric).discrepancy =
        ((selected.pairs i).test.metric metric).value -
          ((selected.pairs i).test.metric metric).exact ∧
      (selected.pairs i).training.metric.originalWord = (measure i).lossFinal ∧
      BinaryFloat.toRat (measure i).lossFinal = some (selected.pairs i).training.metric.value := by
  obtain rfl := (originalMeasures_iff input designation measure).mp premise
  obtain ⟨_, raw, payload, projected⟩ :=
    EmpiricalPairedSelection.original_pair _ _ _ _ _ _ _ _ _ accepted i
  have sameRaw : raw = measure i := (Option.some.inj payload).symm
  subst sameRaw
  obtain ⟨_, raw', payload', word, value, exactRate, discrepancy⟩ :=
    EmpiricalPairedSelection.original_test_metric _ _ _ _ _ _ _ _ _ accepted i metric
  have sameRaw' : raw' = measure i := (Option.some.inj payload').symm
  subst sameRaw'
  have observation := (EmpiricalPairedSelection.importSelected_sound _ _ _ _ _ _ _ _ _ accepted).2.2 i
  have predictions := congrArg CheckpointObservation.predictions observation
  change (selected.pairs i).test.predictions = (selected.experiment.observations i).predictions
    at predictions
  obtain ⟨loss, read, _, _, raw'', _, payload'', lossWord, lossValue⟩ :=
    EmpiricalPairedComparison.Input.original_loss _ selected accepted i
  have sameRaw'' : raw'' = measure i := (Option.some.inj payload'').symm
  subst sameRaw''
  have sameLoss : (selected.pairs i).training.metric = loss := Option.some.inj read
  subst sameLoss
  refine ⟨projected, word, value, ?_, discrepancy, lossWord, lossValue⟩
  rw [predictions]
  exact exactRate

/-- Rounded slice minimizer sets in both directions, with every tie, and their
minima are those of the designated input. -/
theorem roundedSlices_transport (premise : OriginalMeasures input designation measure)
    (metric : ClassificationMetric) :
    (EmpiricalRoundedSlices.importSlices input metric).map (fun slices =>
        (slices.bestDecays, slices.bestRates, slices.decayMinimum, slices.rateMinimum)) =
      (EmpiricalRoundedSlices.importSlices (designation.input measure) metric).map (fun slices =>
        (slices.bestDecays, slices.bestRates, slices.decayMinimum, slices.rateMinimum)) := by
  obtain rfl := (originalMeasures_iff input designation measure).mp premise
  rfl

/-- Possible and guaranteed first-k configuration sets of the tied rank
intervals are those of the designated input. -/
theorem ranks_transport (premise : OriginalMeasures input designation measure)
    (metric : ClassificationMetric) (cutoff : ℕ) :
    (EmpiricalConfigurationRanks.importRanks input metric).map (fun ranked =>
        (ranked.firstKPossible cutoff, ranked.firstKGuaranteed cutoff)) =
      (EmpiricalConfigurationRanks.importRanks (designation.input measure) metric).map
        (fun ranked => (ranked.firstKPossible cutoff, ranked.firstKGuaranteed cutoff)) := by
  obtain rfl := (originalMeasures_iff input designation measure).mp premise
  rfl

end Original

section OriginalPairs

open EmpiricalPairedComparison (Input)
open EmpiricalLossExperiment (RawObservation)

variable {n classes : ℕ} {expected : EvaluationSet n classes}
  {rB dB kB trainB testB rC dC kC trainC testC : ℕ}
  {inputB : Input expected rB dB kB trainB testB} {inputC : Input expected rC dC kC trainC testC}
  {designationB : OriginalDesignation expected rB dB kB trainB testB}
  {designationC : OriginalDesignation expected rC dC kC trainC testC}
  {measureB : ObservationIndex rB dB kB → RawObservation trainB testB}
  {measureC : ObservationIndex rC dC kC → RawObservation trainC testC}

/-- Terminal endpoint comparisons of original inputs, with and without the
budget gate: the retained pairs of tied configurations and every report are
those of the designated inputs. -/
theorem endpointQuery_transport (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) :
    (EmpiricalEndpointComparison.query inputB inputC baselineMetric candidateMetric
        reportMetric).map (fun table => (table.pairs, table.report)) =
      (EmpiricalEndpointComparison.query (designationB.input measureB)
        (designationC.input measureC) baselineMetric candidateMetric reportMetric).map
        (fun table => (table.pairs, table.report)) ∧
    (EmpiricalEndpointComparison.querySameBudget inputB inputC baselineMetric candidateMetric
        reportMetric).map (fun table => (table.pairs, table.report)) =
      (EmpiricalEndpointComparison.querySameBudget (designationB.input measureB)
        (designationC.input measureC) baselineMetric candidateMetric reportMetric).map
        (fun table => (table.pairs, table.report)) := by
  obtain rfl := (originalMeasures_iff inputB designationB measureB).mp premiseB
  obtain rfl := (originalMeasures_iff inputC designationC measureC).mp premiseC
  exact ⟨rfl, rfl⟩

/-- Every report of an accepted endpoint comparison reads the designated
experiment's original metric words at the selected endpoints, with the
designated budgets; its rounded difference splits into the exact difference and
the two signed discrepancies. -/
theorem endpointReport_designated (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    {baselineMetric candidateMetric reportMetric : ClassificationMetric}
    {table : EmpiricalEndpointComparison.Table inputB inputC baselineMetric candidateMetric
      reportMetric}
    (accepted : EmpiricalEndpointComparison.query inputB inputC baselineMetric candidateMetric
      reportMetric = some table)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) :
    (table.report pair).baseline.originalWord =
        (measureB (pair.1.1, pair.1.2, (table.report pair).baselineIndex)).test.final
          reportMetric ∧
      BinaryFloat.toRat ((measureB (pair.1.1, pair.1.2,
        (table.report pair).baselineIndex)).test.final reportMetric) =
          some (table.report pair).baseline.value ∧
      (table.report pair).candidate.originalWord =
        (measureC (pair.2.1, pair.2.2, (table.report pair).candidateIndex)).test.final
          reportMetric ∧
      BinaryFloat.toRat ((measureC (pair.2.1, pair.2.2,
        (table.report pair).candidateIndex)).test.final reportMetric) =
          some (table.report pair).candidate.value ∧
      (table.report pair).baselineBudget =
        designationB.design.plan.budget (table.report pair).baselineIndex ∧
      (table.report pair).candidateBudget =
        designationC.design.plan.budget (table.report pair).candidateIndex ∧
      (table.report pair).difference =
        (table.report pair).exactDifference + (table.report pair).roundingDifference := by
  obtain rfl := (originalMeasures_iff inputB designationB measureB).mp premiseB
  obtain rfl := (originalMeasures_iff inputC designationC measureC).mp premiseC
  obtain ⟨hb, hc⟩ := EmpiricalEndpointComparison.query_sound _ _ _ _ _ _ accepted
  obtain ⟨_, rawB, payloadB, wordB, valueB, _, _⟩ :=
    EmpiricalEndpointComparison.endpoint_original _ table.baseline hb reportMetric pair.1
  obtain ⟨_, rawC, payloadC, wordC, valueC, _, _⟩ :=
    EmpiricalEndpointComparison.endpoint_original _ table.candidate hc reportMetric pair.2
  have sameB : rawB = measureB (pair.1.1, pair.1.2, table.baseline.endpoint pair.1) :=
    (Option.some.inj payloadB).symm
  have sameC : rawC = measureC (pair.2.1, pair.2.2, table.candidate.endpoint pair.2) :=
    (Option.some.inj payloadC).symm
  subst sameB sameC
  exact ⟨wordB, valueB, wordC, valueC, rfl, rfl,
    EmpiricalEndpointComparison.query_difference table accepted pair⟩

/-- Relative improvement of an accepted endpoint report is computed from the
decoded designated words at the selected endpoints, with a positive designated
baseline value. -/
theorem endpointRelative_designated (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    {baselineMetric candidateMetric reportMetric : ClassificationMetric}
    {table : EmpiricalEndpointComparison.Table inputB inputC baselineMetric candidateMetric
      reportMetric}
    (accepted : EmpiricalEndpointComparison.query inputB inputC baselineMetric candidateMetric
      reportMetric = some table)
    (pair : (Fin rB × Fin dB) × (Fin rC × Fin dC)) {q : ℚ}
    (relative : (table.report pair).relative = some q) :
    ∃ baselineValue candidateValue : ℚ,
      BinaryFloat.toRat ((measureB (pair.1.1, pair.1.2,
          (table.report pair).baselineIndex)).test.final reportMetric) = some baselineValue ∧
        BinaryFloat.toRat ((measureC (pair.2.1, pair.2.2,
          (table.report pair).candidateIndex)).test.final reportMetric) = some candidateValue ∧
        0 < baselineValue ∧ q = (baselineValue - candidateValue) / baselineValue := by
  obtain ⟨_, valueB, _, valueC, _⟩ :=
    endpointReport_designated premiseB premiseC accepted pair
  obtain ⟨positive, formula⟩ := (EmpiricalEndpointComparison.Report.relative_some_iff _ q).mp relative
  exact ⟨_, _, valueB, valueC, positive, formula⟩

/-- First-crossing epoch ratio queries of original inputs are those of the
designated inputs. -/
theorem firstCrossing_transport (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    (baselineMetric candidateMetric reportMetric : ClassificationMetric) (target : ℚ)
    (baselineCell : Fin rB × Fin dB) (candidateCell : Fin rC × Fin dC) :
    EmpiricalFirstCrossing.compareInputs inputB inputC baselineMetric candidateMetric reportMetric
        target baselineCell candidateCell =
      EmpiricalFirstCrossing.compareInputs (designationB.input measureB)
        (designationC.input measureC) baselineMetric candidateMetric reportMetric target
        baselineCell candidateCell := by
  obtain rfl := (originalMeasures_iff inputB designationB measureB).mp premiseB
  obtain rfl := (originalMeasures_iff inputC designationC measureC).mp premiseC
  rfl

/-- A first-crossing epoch ratio computed on the records is the designated
ratio, equal to the quotient of the designated absolute epochs; both attaining
metrics read the designated experiment's original words at or below the
target. -/
theorem firstCrossing_designated (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    {baselineMetric candidateMetric reportMetric : ClassificationMetric} {target : ℚ}
    {baselineCell : Fin rB × Fin dB} {candidateCell : Fin rC × Fin dC}
    {result : EmpiricalFirstCrossing.Speedup kB kC}
    (computed : EmpiricalFirstCrossing.compareInputs inputB inputC baselineMetric candidateMetric
      reportMetric target baselineCell candidateCell = some result) :
    EmpiricalFirstCrossing.compareInputs (designationB.input measureB)
        (designationC.input measureC) baselineMetric candidateMetric reportMetric target
        baselineCell candidateCell = some result ∧
      result.factor = ((designationB.startEpoch + result.baseline.index.val : ℕ) : ℚ) /
        ((designationC.startEpoch + result.candidate.index.val : ℕ) : ℚ) ∧
      0 < designationC.startEpoch + result.candidate.index.val ∧
      result.baseline.metric.value ≤ target ∧ result.candidate.metric.value ≤ target ∧
      result.baseline.metric.originalWord =
        (measureB (baselineCell.1, baselineCell.2, result.baseline.index)).test.final
          reportMetric ∧
      BinaryFloat.toRat ((measureB (baselineCell.1, baselineCell.2,
        result.baseline.index)).test.final reportMetric) = some result.baseline.metric.value ∧
      result.candidate.metric.originalWord =
        (measureC (candidateCell.1, candidateCell.2, result.candidate.index)).test.final
          reportMetric ∧
      BinaryFloat.toRat ((measureC (candidateCell.1, candidateCell.2,
        result.candidate.index)).test.final reportMetric) = some result.candidate.metric.value := by
  obtain rfl := (originalMeasures_iff inputB designationB measureB).mp premiseB
  obtain rfl := (originalMeasures_iff inputC designationC measureC).mp premiseC
  obtain ⟨b, c, hb, hc, lb, lc, _⟩ :=
    EmpiricalFirstCrossing.compareInputs_sound _ _ _ _ _ _ _ _ _ computed
  obtain ⟨_, _, attainedB, _, _, rawB, _, payloadB, wordB, valueB, _, _⟩ :=
    EmpiricalFirstCrossing.query_original_first _ _ _ _ _ hb _ _ lb
  obtain ⟨_, _, attainedC, _, _, rawC, _, payloadC, wordC, valueC, _, _⟩ :=
    EmpiricalFirstCrossing.query_original_first _ _ _ _ _ hc _ _ lc
  obtain ⟨ratio, positive, _⟩ :=
    EmpiricalFirstCrossing.compareInputs_epoch_ratio _ _ _ _ _ _ _ _ _ computed
  have sameB : rawB = measureB (baselineCell.1, baselineCell.2, result.baseline.index) :=
    (Option.some.inj payloadB).symm
  have sameC : rawC = measureC (candidateCell.1, candidateCell.2, result.candidate.index) :=
    (Option.some.inj payloadC).symm
  subst sameB sameC
  exact ⟨computed, ratio, positive, attainedB, attainedC, wordB, valueB, wordC, valueC⟩

/-- Matched-loss query of complete original inputs: the returned set of all
matching pairs is that of the designated inputs. -/
theorem pairedComparison_transport (premiseB : OriginalMeasures inputB designationB measureB)
    (premiseC : OriginalMeasures inputC designationC measureC)
    (baselineMetric candidateMetric : ClassificationMetric) (tolerance : ℚ) :
    EmpiricalPairedComparison.compareInputs inputB inputC baselineMetric candidateMetric tolerance =
      EmpiricalPairedComparison.compareInputs (designationB.input measureB)
        (designationC.input measureC) baselineMetric candidateMetric tolerance := by
  obtain rfl := (originalMeasures_iff inputB designationB measureB).mp premiseB
  obtain rfl := (originalMeasures_iff inputC designationC measureC).mp premiseC
  rfl

end OriginalPairs

/-! Decomposition of the premise, measurement functions read off complete
records, the exact-count premise and rounded coordinate queries on original
inputs. -/

section Decomposition

variable {ι α : Type*} [Fintype ι]

/-- The premise is the payload identification together with the importers'
computed completeness check. -/
theorem suppliesMeasurements_iff_payloads_complete (entries : ι → ResultEntry α)
    (measure : ι → α) :
    SuppliesMeasurements entries measure ↔
      (∀ i, (entries i).payload = some (measure i)) ∧ complete entries = true := by
  constructor
  · intro premise
    exact ⟨fun i => (premise i).2, complete_of_supplies premise⟩
  · rintro ⟨payloads, checked⟩ i
    exact ⟨((complete_iff_all_present entries).mp checked i).1, payloads i⟩

/-- Every complete table satisfies the premise for the measurement function read
off it by the existing importer. -/
theorem supplies_extract {entries : ι → ResultEntry α} (h : complete entries = true) :
    SuppliesMeasurements entries (extract entries h) :=
  fun i => extract_preserves entries h i

end Decomposition

section Counts

variable {ι : Type*}

/-- The record-to-experiment premise for exact-count records: every declared
index carries a complete record whose payload is the designated exact count of
examples and of top-1 and top-5 errors. -/
def CountsMeasures (entries : ι → ResultEntry ClassificationCounts)
    (measure : ι → ClassificationCounts) : Prop :=
  ∀ i, (entries i).status = .complete ∧ (entries i).payload = some (measure i)

theorem countsMeasures_iff (entries : ι → ResultEntry ClassificationCounts)
    (measure : ι → ClassificationCounts) :
    CountsMeasures entries measure ↔ SuppliesMeasurements entries measure :=
  Iff.rfl

end Counts

section ReadOff

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

/-- Complete prediction records satisfy the premise for their own declared method
and convention and the predictions read off them. -/
theorem PredictionRecords.measures_of_complete (records : PredictionRecords s design grid)
    (h : complete records.entries = true) :
    records.Measures ⟨records.method, records.convention⟩ (extract records.entries h) :=
  ⟨rfl, rfl, supplies_extract h⟩

/-- Complete loss records satisfy the premise for their own declared method and
convention and the observations read off them. -/
theorem LossRecords.measures_of_complete {batchSizes : ObservationIndex r d k → List ℕ}
    (records : LossRecords s design grid batchSizes) (h : complete records.entries = true) :
    records.Measures ⟨records.method, records.convention⟩ (extract records.entries h) :=
  ⟨rfl, rfl, supplies_extract h⟩

end ReadOff

section OriginalInputs

open EmpiricalPairedComparison (Input)
open EmpiricalLossExperiment (RawObservation)

variable {n classes r d k trainBatches testBatches : ℕ} {expected : EvaluationSet n classes}

/-- A complete original input satisfies the premise for the description declared
by it and the captures read off it. -/
theorem originalMeasures_of_complete (input : Input expected r d k trainBatches testBatches)
    (h : complete input.entries = true) :
    OriginalMeasures input ⟨input.startEpoch, input.design, input.grid, input.sizes,
      input.method, input.convention⟩ (extract input.entries h) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, supplies_extract h⟩

variable {input : Input expected r d k trainBatches testBatches}
  {designation : OriginalDesignation expected r d k trainBatches testBatches}
  {measure : ObservationIndex r d k → RawObservation trainBatches testBatches}

/-- Coordinate alternatives on the rounded reports of original inputs: the
computed check is that of the designated input, and a positive check over the
full declared domains on the records gives the designated full-axis
consequences. -/
theorem roundedCoordinates_transport (premise : OriginalMeasures input designation measure)
    (metric : ClassificationMetric) (A : Finset (Fin r)) (D : Finset (Fin d))
    (a₀ : Fin r) (d₀ : Fin d) :
    EmpiricalRoundedCoordinates.checkInput input metric A D a₀ d₀ =
        EmpiricalRoundedCoordinates.checkInput (designation.input measure) metric A D a₀ d₀ ∧
      (EmpiricalRoundedCoordinates.checkInput input metric Finset.univ Finset.univ a₀ d₀ =
          some true →
        ∃ q : EmpiricalRoundedCoordinates.Query (designation.input measure) metric,
          EmpiricalRoundedCoordinates.importQuery (designation.input measure) metric
              Finset.univ Finset.univ a₀ d₀ = some q ∧
            (designation.input measure).select = some q.slices.selected ∧
            q.slices.bestRates d₀ = {a₀} ∧ q.slices.bestDecays a₀ = {d₀} ∧
            (a₀, d₀) ∉ q.slices.selected.configurations metric) := by
  obtain rfl := (originalMeasures_iff input designation measure).mp premise
  refine ⟨rfl, fun computed => ?_⟩
  obtain ⟨q, imported, selected, _, rates, decays, base⟩ :=
    EmpiricalRoundedCoordinates.checkInput_full_axis_consequences _ metric a₀ d₀ computed
  exact ⟨q, imported, selected, rates, decays, base⟩

end OriginalInputs

end AdamW.RecordPremise
