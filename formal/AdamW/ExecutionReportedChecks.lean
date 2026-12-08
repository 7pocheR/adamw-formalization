import AdamW.ExecutionPaperInputs

/-!
# Discriminating checks of the reported route

Everything in the first part is synthetic: the existing four-example evaluation
set `ExperimentComparisons.Examples.evaluation`, its two-by-three grid with
learning rates `1/100, 1/50` and decay coefficients `0, 1/1000, 1/500`, the
existing design `ExperimentDesign.Examples.finalDesign` (checkpoints at budgets
1, 2, 2 and 4 epochs, all eligible, final eligible endpoint, horizon 4), and
constant prediction tables. None of these objects is a paper value or a
measurement of Adam or AdamW.

The checks change one convention at a time and show that the quantity, and hence
the reported-observation premise and the replicated value, is rejected: method,
coefficient convention, grid values (same indices, other values), a sub-grid,
the selected cells, horizon, checkpoint budgets, eligibility, endpoint budget,
endpoint rule, declared conditions, evaluation examples, seed convention, and one
execution identifier listed twice, including under different seed labels.
Agreement rejects incompatible metric, unit, selection domain, budget, horizon,
evaluation set and seed convention whatever the tolerance; a reading with lower
bound above its upper bound cannot be formed; and a value that agrees with a
reading within a tolerance is not thereby the quantity of any runs
(`tolerance_not_quantity`).

The last part concerns the paper inputs: a mutation of one bound of one
reading (the upper bound of the AdamW grid minimum of Figure 2 raised from 4
to 5 percent) makes the readings of `adamw_below_adam` overlap, so the order is
no longer determined (`mutated_adamw_reading_undetermined`).
-/

namespace AdamW.Execution.ReportedChecks

open ExperimentComparisons ExperimentDesign
open ExperimentComparisons.Examples (evaluation predictions grid)
open ExperimentDesign.Examples (finalDesign)

/-! ## Synthetic setting -/

/-- Top-1 errors of the synthetic cells: `(2, 1, 1)` at the first learning rate
and `(1, 3, 3)` at the second. -/
def errors : Fin 2 → Fin 3 → ℕ := fun a d =>
  if a = 0 then (if d = 0 then 2 else 1) else (if d = 0 then 1 else 3)

/-- A synthetic experiment whose cell `(a, d)` has the given number of top-1
errors at every checkpoint. -/
def experiment (method : Method) (convention : CoefficientConvention) (errs : Fin 2 → Fin 3 → ℕ) :
    Experiment evaluation finalDesign grid :=
  ⟨method, convention, fun a d => ⟨fun _ => predictions (errs a d) 0⟩⟩

def run : Experiment evaluation finalDesign grid := experiment .adamw .normalizedDecay errors

/-- A second synthetic run with one error more at the first cell. -/
def run' : Experiment evaluation finalDesign grid :=
  experiment .adamw .normalizedDecay fun a d => if a = 0 ∧ d = 0 then 3 else errors a d

/-- The synthetic meaning: minimum over all six cells of the final top-1 error in
percent of one run, with every part declared. -/
def meaning : MeasurementMeaning where
  metric := .top1
  unit := .percent
  method := .adamw
  conventions := some [.normalizedDecay]
  learningRates := .values [1 / 100, 1 / 50]
  decays := .values [0, 1 / 1000, 1 / 500]
  domain := .all
  plan := ⟨.epochs, some 4, some .finalEligible, some [1, 2, 2, 4], some [true, true, true, true], some 4⟩
  conditions := ⟨some 26, some 2, some 64, some 4, some 2, some 1, some true, some true, some true, some .fixed⟩
  evaluation := ⟨"synthetic", "test", some (["a", "b", "c", "d"], [0, 0, 0, 0])⟩
  seeds := .single

/-- The synthetic quantity: one error in four, 25 percent, at the minimizing cells. -/
theorem quantity_value : meaning.quantity [(⟨0, 0⟩, run)] = some 25 := by
  decide +kernel

/-- A node domain gives the cell's own score; a domain restricted to nonzero
decay gives the minimum over those cells. -/
theorem quantity_domains :
    ({ meaning with domain := .both (.rateEq (1 / 50)) (.decayEq (1 / 500)) } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, run)] = some 75 ∧
      ({ meaning with domain := .decayNe 0 } : MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = some 25 ∧
      ({ meaning with domain := .both (.rateEq (1 / 50)) (.decayNe 0) } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, run)] = some 75 := by
  decide +kernel

/-! ## Rejected runs, grids, designs, conditions and evaluation sets -/

/-- Method and coefficient convention are checked for every run. -/
theorem rejects_method_convention :
    meaning.quantity [(⟨0, 0⟩, experiment .adam .normalizedDecay errors)] = none ∧
      meaning.quantity [(⟨0, 0⟩, experiment .adamw .rawDecay errors)] = none ∧
      ({ meaning with conventions := none } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, experiment .adamw .rawDecay errors)] = some 25 := by
  decide +kernel

/-- A grid with the same indices and other learning rates. -/
def otherGrid : ParameterGrid 2 3 where
  learningRate a := (a.val + 1 : ℚ) / 10
  decay d := (d.val : ℚ) / 1000
  learningRate_unique := by
    intro a b h
    apply Fin.ext
    have heq : (a.val : ℚ) = b.val := by dsimp at h; linarith
    exact_mod_cast heq
  decay_unique := by
    intro a b h
    apply Fin.ext
    have heq : (a.val : ℚ) = b.val := by dsimp at h; linarith
    exact_mod_cast heq

/-- The one-cell grid holding only the first learning rate and decay. -/
def subGrid : ParameterGrid 1 1 where
  learningRate _ := 1 / 100
  decay _ := 0
  learningRate_unique := fun a b _ => Subsingleton.elim a b
  decay_unique := fun a b _ => Subsingleton.elim a b

/-- The selection domain is checked by values, not indices: the same table of
predictions over a grid with other learning rates, or over the one-cell sub-grid,
is rejected; a domain that selects a value the grid does not contain gives no
quantity. -/
theorem rejects_selection_domain :
    meaning.quantity [(⟨0, 0⟩, (⟨.adamw, .normalizedDecay, fun a d => ⟨fun _ => predictions (errors a d) 0⟩⟩ :
      Experiment evaluation finalDesign otherGrid))] = none ∧
    meaning.quantity [(⟨0, 0⟩, (⟨.adamw, .normalizedDecay, fun _ _ => ⟨fun _ => predictions 2 0⟩⟩ :
      Experiment evaluation finalDesign subGrid))] = none ∧
    ({ meaning with domain := .rateEq (1 / 3) } : MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none := by
  decide +kernel

/-- Horizon, checkpoint budgets, eligibility, endpoint budget and endpoint rule
are checked against the design and the selected endpoints. -/
theorem rejects_plan :
    ({ meaning with plan := { meaning.plan with horizon := some 100 } } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with plan := { meaning.plan with budgets := some [50, 100, 100, 100] } } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with plan := { meaning.plan with eligible := some [false, false, false, true] } } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with plan := { meaning.plan with endpointBudget := some 2 } } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with plan := { meaning.plan with rule := some (.earliestBest .top1) } } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none := by
  decide +kernel

/-- A design whose plan declares checkpoints at 50, 100, 100 and 100 epochs and
a horizon of 100 epochs, with the same predictions. -/
def longPlan : CheckpointPlan .epochs 4 where
  budget i := if i = 0 then 50 else 100
  budget_nonneg := by decide
  budget_monotone := by decide
  eligible := Finset.univ

def longDesign : Design .epochs 4 :=
  ⟨longPlan, 100, by norm_num, by decide, .finalEligible, ExperimentDesign.Examples.conditions⟩

/-- A meaning that declares the executed budgets rejects the same predictions
filed under a design with other budgets and horizon. -/
theorem rejects_other_design :
    meaning.quantity [(⟨0, 0⟩, (⟨.adamw, .normalizedDecay, fun a d => ⟨fun _ => predictions (errors a d) 0⟩⟩ :
      Experiment evaluation longDesign grid))] = none := by
  decide +kernel

/-- Declared conditions are checked field by field. -/
theorem rejects_conditions :
    ({ meaning with conditions := { meaning.conditions with depth := some 20 } } : MeasurementMeaning).quantity
        [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with conditions := { meaning.conditions with schedule := some .cosine } } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with conditions := { meaning.conditions with batchSize := none } } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = some 25 := by
  decide +kernel

/-- Four test examples with other identifiers and the same labels. -/
def otherEvaluation : EvaluationSet 4 6 where
  nonempty := by decide
  exampleId i := if i = 0 then "w" else if i = 1 then "x" else if i = 2 then "y" else "z"
  uniqueIds := by decide
  target _ := 0

/-- The evaluation set is checked by its examples and labels when the meaning
lists them: predictions scored on other examples are rejected, and a meaning
listing other labels rejects the designated set. An identity by name only checks
nothing. -/
theorem rejects_evaluation_set :
    meaning.quantity [(⟨0, 0⟩, (⟨.adamw, .normalizedDecay, fun a d => ⟨fun _ => predictions (errors a d) 0⟩⟩ :
      Experiment otherEvaluation finalDesign grid))] = none ∧
    ({ meaning with evaluation := ⟨"synthetic", "test", some (["a", "b", "c", "d"], [0, 0, 0, 1])⟩ } :
      MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none ∧
    ({ meaning with evaluation := ⟨"synthetic", "test", none⟩ } : MeasurementMeaning).quantity
      [(⟨0, 0⟩, (⟨.adamw, .normalizedDecay, fun a d => ⟨fun _ => predictions (errors a d) 0⟩⟩ :
        Experiment otherEvaluation finalDesign grid))] = some 25 := by
  decide +kernel

/-- Seed conventions: one run never denotes a mean over two declared seeds; the
mean over the declared seeds is taken cell by cell before the minimum; runs
listed in another order than the declared seeds, two runs for a single-run
meaning, and repeated seeds for an unstated convention are rejected. -/
theorem seed_conventions :
    ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity [(⟨0, 0⟩, run)] = none ∧
      ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨1, 1⟩, run')] =
        some 25 ∧
      ({ meaning with seeds := .mean [0, 1], domain := .both (.rateEq (1 / 100)) (.decayEq 0) } :
        MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨1, 1⟩, run')] = some (125 / 2) ∧
      ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity [(⟨1, 1⟩, run'), (⟨0, 0⟩, run)] = none ∧
      meaning.quantity [(⟨0, 0⟩, run), (⟨1, 1⟩, run')] = none ∧
      ({ meaning with seeds := .unstated } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨1, 0⟩, run')] = none ∧
      ({ meaning with seeds := .unstated } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨1, 1⟩, run')] = some 25 := by
  decide +kernel

/-- Repeating a designated execution identifier is rejected, even under two
seed labels or with different outcomes. -/
theorem repeated_run_rejected :
    ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨0, 1⟩, run)] = none ∧
      ({ meaning with seeds := .unstated } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨0, 1⟩, run)] = none ∧
      replicatedOf { meaning with seeds := .mean [0, 1] } [(⟨0, 0⟩, run), (⟨0, 1⟩, run)] = none ∧
      ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity [(⟨0, 0⟩, run), (⟨0, 1⟩, run')] = none := by
  decide +kernel

/-- Equal outcomes do not prevent designated executions from contributing to
a mean, on either the reported or replication route. -/
theorem equal_outcomes_accepted :
    ({ meaning with seeds := .mean [0, 1] } : MeasurementMeaning).quantity
        [(⟨10, 0⟩, run), (⟨20, 1⟩, run)] = some 25 ∧
      ({ meaning with seeds := .unstated } : MeasurementMeaning).quantity
        [(⟨10, 0⟩, run), (⟨20, 1⟩, run)] = some 25 ∧
      replicatedOf { meaning with seeds := .mean [0, 1] }
        [(⟨10, 0⟩, run), (⟨20, 1⟩, run)] =
        some ⟨{ meaning with seeds := .mean [0, 1] }, 25⟩ := by
  decide +kernel

/-- Multiplicity is preserved: three executions with errors 0, 0 and 1 give
the mean 1/3, not the mean of the distinct outcome values. -/
theorem repeated_outcome_multiplicity :
    ({ meaning with unit := .fraction, seeds := .mean [0, 1, 2] } : MeasurementMeaning).quantity
      [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
       (⟨20, 1⟩, experiment .adamw .normalizedDecay fun _ _ => 0),
       (⟨30, 2⟩, experiment .adamw .normalizedDecay fun _ _ => 4)] = some (1 / 3) := by
  decide +kernel

/-- Selection follows averaging at each cell. Opposite best learning rates
give a minimum mean error of 1/2 although each run's own minimum is zero. -/
theorem mean_before_minimum :
    meaning.quantity
      [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4)] = some 0 ∧
      meaning.quantity
        [(⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)] = some 0 ∧
      ({ meaning with unit := .fraction, seeds := .mean [0, 1] } : MeasurementMeaning).quantity
        [(⟨10, 0⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 0 else 4),
         (⟨20, 1⟩, experiment .adamw .normalizedDecay fun a _ => if a = 0 then 4 else 0)] = some (1 / 2) := by
  decide +kernel

/-- For every run, a single run never satisfies a reported mean over two seeds. -/
theorem single_run_never_mean (obs : ReportedObservation) (h : obs.meaning.seeds = .mean [0, 1]) (label : RunLabel)
    (e : Experiment evaluation finalDesign grid) : ¬ ReportedHolds obs [(label, e)] :=
  not_reportedHolds_of_quantity (MeasurementMeaning.single_run_not_mean h (by decide) label e)

/-! ## The reported route: order and agreement -/

/-- The plan that the synthetic reported value declares: the final eligible
endpoint at budget 4 of a horizon of 4 epochs; checkpoint budgets and
eligibility not declared. -/
def reportedPlan : PlanDeclaration := ⟨.epochs, some 4, some .finalEligible, none, none, some 4⟩

/-- The synthetic reported meaning: seed convention not stated, evaluation set by
name only. -/
def reportedMeaning : MeasurementMeaning :=
  { meaning with seeds := .unstated, plan := reportedPlan, evaluation := ⟨"synthetic", "test", none⟩ }

/-- A synthetic reported observation of the meaning, printed as `25` percent
with no decimals and read as rounded to nearest. -/
def reported : ReportedObservation :=
  ⟨⟨"synthetic", "none", "none", "none"⟩, reportedMeaning, .printed 25 0 .nearest⟩

/-- The synthetic run satisfies the premise of the reported observation. -/
theorem reported_holds : ReportedHolds reported [(⟨0, 0⟩, run)] :=
  ⟨25, by decide +kernel, by decide +kernel⟩

/-- A synthetic second observation: the minimum over the cells with the second
learning rate and a nonzero decay coefficient, printed as `75.0` with one
decimal. -/
def reportedRow : ReportedObservation :=
  ⟨⟨"synthetic", "none", "none", "none"⟩,
    { reported.meaning with domain := .both (.rateEq (1 / 50)) (.decayNe 0) }, .printed 750 1 .nearest⟩

/-- Separated readings determine the order; the classification is `below`. -/
theorem reported_separated :
    ReportedHolds reportedRow [(⟨0, 0⟩, run)] ∧ orderStatus reported.reading reportedRow.reading = .below ∧
      ∃ qa qb, reported.meaning.quantity [(⟨0, 0⟩, run)] = some qa ∧
        reportedRow.meaning.quantity [(⟨0, 0⟩, run)] = some qb ∧ qa < qb := by
  have h : ReportedHolds reportedRow [(⟨0, 0⟩, run)] := ⟨75, by decide +kernel, by decide +kernel⟩
  have hs : orderStatus reported.reading reportedRow.reading = .below := by decide +kernel
  exact ⟨h, hs, reported_lt_of_status reported_holds h hs⟩

/-- Overlapping figure readings admit values in both strict orders, so the
order is undetermined by the readings. -/
theorem reported_overlap :
    orderStatus (.figure 20 30 (by norm_num) "synthetic") (.figure 25 35 (by norm_num) "synthetic") =
        .undetermined ∧
      (∃ qa qb, (Reading.figure 20 30 (by norm_num) "synthetic").Admits qa ∧
        (Reading.figure 25 35 (by norm_num) "synthetic").Admits qb ∧ qa < qb) ∧
      (∃ qa qb, (Reading.figure 20 30 (by norm_num) "synthetic").Admits qa ∧
        (Reading.figure 25 35 (by norm_num) "synthetic").Admits qb ∧ qb < qa) := by
  refine ⟨by decide +kernel, readings_both_strict_orders _ _ (by norm_num [Reading.lower, Reading.upper])
    (by norm_num [Reading.lower, Reading.upper]) (by norm_num [Reading.lower, Reading.upper])
    (by norm_num [Reading.lower, Reading.upper])⟩

/-- The replicated value of the complete synthetic meaning. -/
def replicated : ReplicatedQuantity := ⟨meaning, 25⟩

theorem replicated_value : replicatedOf meaning [(⟨0, 0⟩, run)] = some replicated := by
  decide +kernel

def zeroTolerance : Tolerance := ⟨0, le_rfl, "synthetic: exact comparison"⟩

/-- The complete replicated meaning refines the reported one (unstated seeds,
undeclared budgets and eligibility, evaluation set by name), and the value
agrees with the reading at tolerance zero. -/
theorem replicated_agrees : Agrees reported replicated zeroTolerance := by
  decide +kernel

/-- Incompatible metric, unit, selection domain, budget, horizon, evaluation set
and seed convention are never in agreement, whatever the tolerance. -/
theorem agreement_rejects (t : Tolerance) :
    ¬ Agrees reported ⟨{ meaning with metric := .top5 }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with unit := .fraction }, 1 / 4⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with domain := .rateEq (1 / 100) }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with learningRates := .values [1 / 10, 1 / 5] }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with plan := { meaning.plan with endpointBudget := some 2 } }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with plan := { meaning.plan with horizon := some 100 } }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with evaluation := { meaning.evaluation with dataset := "other" } }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with evaluation := { meaning.evaluation with examples := none } }, 25⟩ t ∧
      ¬ Agrees { reported with meaning := { reported.meaning with seeds := .mean [0, 1] } } replicated t ∧
      ¬ Agrees reported ⟨{ meaning with seeds := .unstated }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with conventions := some [.l2] }, 25⟩ t ∧
      ¬ Agrees reported ⟨{ meaning with conventions := some [.rawDecay, .normalizedDecay] }, 25⟩ t := by
  refine ⟨not_agrees_of_conventions (Or.inl (by decide)) t,
    not_agrees_of_conventions (Or.inr (Or.inl (by decide))) t,
    not_agrees_of_conventions (Or.inr (Or.inr (Or.inr (Or.inl (by decide))))) t,
    not_agrees_of_not_refines (by decide +kernel) t,
    not_agrees_of_plan (Or.inr (Or.inr (Or.inr ⟨4, rfl, by decide⟩))) t,
    not_agrees_of_plan (Or.inl ⟨4, rfl, by decide⟩) t,
    not_agrees_of_not_refines (by decide +kernel) t,
    not_agrees_of_conventions (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) t,
    not_agrees_of_conventions (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) t,
    not_agrees_of_conventions (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by decide)))))) t,
    not_agrees_of_not_refines (by decide +kernel) t, not_agrees_of_not_refines (by decide +kernel) t⟩

/-- Printed precision and the rounding assumption: `25` read as rounded to
nearest admits `[24.5, 25.5]`; `25.6` agrees only with a positive tolerance; read
under an unknown rounding rule the interval is `[24, 26]`. -/
theorem printed_precision :
    reported.reading.lower = 49 / 2 ∧ reported.reading.upper = 51 / 2 ∧
      ¬ Agrees reported ⟨meaning, 128 / 5⟩ zeroTolerance ∧
      Agrees reported ⟨meaning, 128 / 5⟩ ⟨1 / 5, by norm_num, "synthetic: one fifth of a percentage point"⟩ ∧
      (Reading.printed 25 0 .withinOneUnit).lower = 24 ∧ (Reading.printed 25 0 .withinOneUnit).upper = 26 := by
  decide +kernel

/-- No reading has its lower bound above its upper bound: a malformed reading
cannot be formed, so no premise hypothesizes one. -/
theorem malformed_excluded : ¬ ∃ r : Reading, r.lower = 1 ∧ r.upper = 0 := by
  rintro ⟨r, h1, h0⟩
  have := r.lower_le_upper
  rw [h1, h0] at this
  norm_num at this

/-- Tolerance does not make a value a quantity: `13` agrees with a reading of
`12` within a tolerance of one percentage point, yet no single run on the
four-example set gives `13` for the synthetic meaning, because every cell score
is a multiple of 25 percent. -/
theorem tolerance_not_quantity :
    Agrees ⟨⟨"synthetic", "none", "none", "none"⟩, reported.meaning, .printed 12 0 .nearest⟩ ⟨meaning, 13⟩
        ⟨1, by norm_num, "synthetic: one percentage point"⟩ ∧
      ∀ runs : List (RunLabel × Experiment evaluation finalDesign grid), meaning.quantity runs ≠ some 13 := by
  refine ⟨by decide +kernel, fun runs h => ?_⟩
  obtain ⟨⟨⟨hseeds, -⟩, -, -⟩, he, -, c, -, hc⟩ := (MeasurementMeaning.quantity_eq_some_iff meaning runs 13).mp h
  have hlen : runs.length = 1 := by simpa [meaning, SeedConvention.Fits] using hseeds
  rcases runs with _ | ⟨⟨seed, e⟩, _ | ⟨x, rest⟩⟩
  · simp only [List.length_nil] at hlen
    omega
  · rw [cellScore_single] at hc
    have hr : (e.surface he).rate meaning.metric c.1 c.2 =
        ((top1ErrorCount evaluation ((e.surface he).predictions c.1 c.2) : ℕ) : ℚ) / ((4 : ℕ) : ℚ) := rfl
    have hs : meaning.unit.scale = 100 := rfl
    rw [hr, hs] at hc
    push_cast at hc
    have hk : (25 : ℚ) * (top1ErrorCount evaluation ((e.surface he).predictions c.1 c.2) : ℚ) = 13 := by
      linarith
    have hk' : 25 * top1ErrorCount evaluation ((e.surface he).predictions c.1 c.2) = 13 := by
      exact_mod_cast hk
    omega
  · simp only [List.length_cons] at hlen
    omega

/-! ## Paper inputs: a mutation of one interval bound -/

/-- The mutation: the AdamW grid minimum of Figure 2 with its upper
bound raised from 4 to 5 percent. -/
def mutatedAdamwMin : ReportedObservation :=
  { Paper.f2AdamwMin with reading := .figure (15 / 4) 5 (by norm_num) Paper.contourReading }

/-- With the mutated bound the readings of the Adam and AdamW grid minima
overlap: the order is undetermined and admitted values occur with AdamW above
Adam, so `adamw_below_adam` no longer follows from the readings. -/
theorem mutated_adamw_reading_undetermined :
    orderStatus mutatedAdamwMin.reading Paper.f2AdamMin.reading = .undetermined ∧
      ∃ qw qa, mutatedAdamwMin.reading.Admits qw ∧ Paper.f2AdamMin.reading.Admits qa ∧ qa < qw := by
  refine ⟨?_, 5, 19 / 4, ?_, ?_, by norm_num⟩ <;>
    norm_num [orderStatus, mutatedAdamwMin, Paper.f2AdamMin, Paper.contourObservation, Reading.Admits,
      Reading.lower, Reading.upper]

/-- The unmutated readings are separated: `adamw_below_adam` uses exactly this. -/
theorem unmutated_adamw_reading_below :
    orderStatus Paper.f2AdamwMin.reading Paper.f2AdamMin.reading = .below := by
  norm_num [orderStatus, Paper.f2AdamwMin, Paper.f2AdamMin, Paper.contourObservation, Reading.lower,
    Reading.upper]

/-- The paper observations of a comparison have comparable meanings. -/
theorem paper_meanings_comparable :
    Paper.f2AdamwMin.meaning.Comparable Paper.f2AdamMin.meaning ∧
      Paper.f2SgdMin.meaning.Comparable Paper.f2AdamMin.meaning ∧
      Paper.f1AdamCosineMin.meaning.Comparable Paper.f1AdamFixedMin.meaning ∧
      Paper.f3AdamwMin.meaning.Comparable Paper.f3AdamMin.meaning ∧
      Paper.f2SgdNonzeroMin.meaning.Comparable Paper.f2SgdZeroMin.meaning ∧
      ¬ Paper.f4LeftAdamEnd.meaning.Comparable Paper.f4RightAdamEnd.meaning := by
  decide +kernel

end AdamW.Execution.ReportedChecks
