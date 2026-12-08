import AdamW.ReportedPerformanceComparisons
import AdamW.PaperSurfaces.F2Adamw
import AdamW.PaperSurfaces.F2Sgd
import AdamW.PaperSurfaces.F2Sgdw

/-!
Discriminating checks for the reported performance differences. Full Figure 2
node tables reproduce the existing minimum-reading bounds. The measurement
checks retain distinct grids and conventions, and reject mismatched budgets.
Counterexamples concern the admitted interval/table constraints only; no witness
is asserted to be a historical run or an output of a modern implementation.
-/

namespace AdamW.ReportedPerformanceComparisonsChecks

open AdamW.Execution AdamW.Execution.Paper AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedPerformanceComparisons

/-! ## Source-specific metric, grids, selection and budget -/

theorem figure2_meanings_retained :
    f2AdamwMin.meaning.Comparable f2SgdMin.meaning ∧
    f2AdamwMin.meaning.Comparable f2SgdwMin.meaning ∧
    f2AdamwMin.meaning.metric = .top1 ∧ f2AdamwMin.meaning.unit = .percent ∧
    f2AdamwMin.meaning.method = .adamw ∧ f2SgdMin.meaning.method = .sgd ∧
    f2SgdwMin.meaning.method = .sgdw ∧
    f2AdamwMin.meaning.domain = .all ∧ f2SgdMin.meaning.domain = .all ∧
    f2SgdwMin.meaning.domain = .all ∧
    f2AdamwMin.meaning.plan.unit = .epochs ∧
    f2AdamwMin.meaning.plan.horizon = some 100 ∧
    f2AdamwMin.meaning.plan.endpointBudget = some 100 ∧
    f2AdamwMin.meaning.plan.rule = some .finalEligible ∧
    f2AdamwMin.meaning.evaluation = cifar10Test ∧
    f2AdamwMin.meaning.conditions.depth = some 26 ∧
    f2AdamwMin.meaning.conditions.residualBranches = some 2 ∧
    f2AdamwMin.meaning.conditions.firstBlockWidth = some 64 ∧
    f2AdamwMin.meaning.conditions.batchSize = some 128 ∧
    f2AdamwMin.meaning.conditions.schedule = some .cosine ∧
    f2AdamwMin.meaning.learningRates = .values adamRates ∧
    f2SgdMin.meaning.learningRates = .values sgdRates ∧
    f2SgdwMin.meaning.learningRates = .values sgdRates ∧
    f2AdamwMin.meaning.learningRates ≠ f2SgdMin.meaning.learningRates ∧
    f2AdamwMin.meaning.decays = .values figure2Decays ∧
    f2SgdMin.meaning.decays = .values figure2Decays ∧
    f2SgdwMin.meaning.decays = .values figure2Decays ∧
    f2SgdMin.meaning.conventions = coupled ∧
    f2AdamwMin.meaning.conventions = decoupled ∧
    f2SgdwMin.meaning.conventions = decoupled ∧
    f2AdamwMin.meaning.seeds = .unstated := by
  decide +kernel

/-- The complete node tables use the very same declared coordinates as the
existing aggregate observations, including AdamW's different learning rates. -/
theorem figure2_table_coordinates :
    List.ofFn F2Adamw.learningRate = adamRates ∧
    List.ofFn F2Sgd.learningRate = sgdRates ∧
    List.ofFn F2Sgdw.learningRate = sgdRates ∧
    List.ofFn F2Adamw.decay = figure2Decays ∧
    List.ofFn F2Sgd.decay = figure2Decays ∧
    List.ofFn F2Sgdw.decay = figure2Decays := by
  decide +kernel

theorem normalization_meanings_retained (t : Fin 3) :
    (S3Cifar.rawMeaning t .all).Comparable (S3Cifar.normMeaning t .all) ∧
    (S3Cifar.rawMeaning t .all).metric = .top1 ∧
    (S3Cifar.rawMeaning t .all).unit = .percent ∧
    (S3Cifar.rawMeaning t .all).method = .adamw ∧
    (S3Cifar.normMeaning t .all).method = .adamw ∧
    (S3Cifar.rawMeaning t .all).plan.horizon = some (S3Cifar.budget t) ∧
    (S3Cifar.rawMeaning t .all).plan.endpointBudget = some (S3Cifar.budget t) ∧
    (S3Cifar.rawMeaning t .all).plan.rule = some .finalEligible ∧
    (S3Cifar.rawMeaning t .all).evaluation = cifar10Test ∧
    (S3Cifar.rawMeaning t .all).conditions.depth = some 26 ∧
    (S3Cifar.rawMeaning t .all).conditions.residualBranches = some 2 ∧
    (S3Cifar.rawMeaning t .all).conditions.firstBlockWidth = some 64 ∧
    (S3Cifar.rawMeaning t .all).conditions.batchSize = some 128 ∧
    (S3Cifar.rawMeaning t .all).conditions.schedule = some .cosine ∧
    (S3Cifar.rawMeaning t .all).conventions = some [.rawDecay] ∧
    (S3Cifar.normMeaning t .all).conventions = some [.normalizedDecay] ∧
    (S3Cifar.rawMeaning t .all).decays = .values (List.ofFn S3Cifar.rawDecay) ∧
    (S3Cifar.normMeaning t .all).decays = .values (List.ofFn S3Cifar.normDecay) ∧
    (S3Cifar.rawMeaning t .all).decays ≠ (S3Cifar.normMeaning t .all).decays ∧
    (S3Cifar.rawMeaning t .all).seeds = .unstated ∧
    (S3Cifar.normMeaning t .all).seeds = .unstated := by
  fin_cases t <;> decide +kernel

/-- Different horizon comparisons are excluded by the existing comparability
relation. The analyzed quantities are Top-1, not the ImageNet Top-5 panels. -/
theorem wrong_budget_and_metric_rejected :
    ¬ (S3Cifar.rawMeaning 0 .all).Comparable (S3Cifar.normMeaning 1 .all) ∧
    ¬ (S3Cifar.rawMeaning 1 .all).Comparable (S3Cifar.normMeaning 2 .all) ∧
    (S3Cifar.rawMeaning 0 .all).metric ≠ .top5 ∧
    f2AdamwMin.meaning.metric ≠ .top5 ∧
    List.ofFn S3Cifar.budget = [25, 100, 400] := by
  decide +kernel

/-! ## Deriving Figure 2 minimum-reading bounds from all 363 node intervals -/

private theorem figure2_cells_nonempty :
    (Finset.univ : Finset (Fin 11 × Fin 11)).Nonempty :=
  ⟨(0, 0), Finset.mem_univ _⟩

theorem figure2_adamw_floors : ∀ a d : Fin 11,
    f2AdamwMin.reading.lower ≤ (F2Adamw.readings a d).lower ∧
    f2AdamwMin.reading.upper ≤ (F2Adamw.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

theorem figure2_sgd_floors : ∀ a d : Fin 11,
    f2SgdMin.reading.lower ≤ (F2Sgd.readings a d).lower ∧
    f2SgdMin.reading.upper ≤ (F2Sgd.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

theorem figure2_sgdw_floors : ∀ a d : Fin 11,
    f2SgdwMin.reading.lower ≤ (F2Sgdw.readings a d).lower ∧
    f2SgdwMin.reading.upper ≤ (F2Sgdw.readings a d).upper := by
  intro a
  fin_cases a <;> decide +kernel

theorem figure2_endpoint_cells :
    (F2Adamw.readings 6 4).lower = f2AdamwMin.reading.lower ∧
    (F2Adamw.readings 6 4).upper = f2AdamwMin.reading.upper ∧
    (F2Sgd.readings 4 6).lower = f2SgdMin.reading.lower ∧
    (F2Sgd.readings 4 6).upper = f2SgdMin.reading.upper ∧
    (F2Sgdw.readings 4 5).lower = f2SgdwMin.reading.lower ∧
    (F2Sgdw.readings 4 5).upper = f2SgdwMin.reading.upper := by
  decide +kernel

private theorem figure2_minimum_admitted (R : Fin 11 → Fin 11 → Reading)
    (reading : Reading) (score : Fin 11 → Fin 11 → ℚ) (cell : Fin 11 × Fin 11)
    (hr : ∀ a d, (R a d).Admits (score a d))
    (hf : ∀ a d, reading.lower ≤ (R a d).lower)
    (hc : (R cell.1 cell.2).upper = reading.upper) :
    reading.Admits
      (minimum Finset.univ (fun c : Fin 11 × Fin 11 => score c.1 c.2)
        figure2_cells_nonempty) := by
  constructor
  · exact AdamW.ReportedSupplement2.le_minimum_of_bound _ _ _
      fun c _ => (hf c.1 c.2).trans (hr c.1 c.2).1
  · calc
      minimum Finset.univ (fun c : Fin 11 × Fin 11 => score c.1 c.2)
          figure2_cells_nonempty ≤ score cell.1 cell.2 :=
        minimum_le _ _ _ (Finset.mem_univ cell)
      _ ≤ (R cell.1 cell.2).upper := (hr cell.1 cell.2).2
      _ = reading.upper := hc

/-- The aggregate interval constraints used by the Figure 2 endpoints follow
from full admitted surfaces; a comparison is not a premise. -/
theorem figure2_minimum_readings_derived (adamw sgd sgdw : Fin 11 → Fin 11 → ℚ)
    (hw : ∀ a d, (F2Adamw.readings a d).Admits (adamw a d))
    (hs : ∀ a d, (F2Sgd.readings a d).Admits (sgd a d))
    (hd : ∀ a d, (F2Sgdw.readings a d).Admits (sgdw a d)) :
    f2AdamwMin.reading.Admits
      (minimum Finset.univ (fun c : Fin 11 × Fin 11 => adamw c.1 c.2) figure2_cells_nonempty) ∧
    f2SgdMin.reading.Admits
      (minimum Finset.univ (fun c : Fin 11 × Fin 11 => sgd c.1 c.2) figure2_cells_nonempty) ∧
    f2SgdwMin.reading.Admits
      (minimum Finset.univ (fun c : Fin 11 × Fin 11 => sgdw c.1 c.2) figure2_cells_nonempty) :=
  ⟨figure2_minimum_admitted _ _ adamw (6, 4) hw
      (fun a d => (figure2_adamw_floors a d).1) figure2_endpoint_cells.2.1,
    figure2_minimum_admitted _ _ sgd (4, 6) hs
      (fun a d => (figure2_sgd_floors a d).1) figure2_endpoint_cells.2.2.2.1,
    figure2_minimum_admitted _ _ sgdw (4, 5) hd
      (fun a d => (figure2_sgdw_floors a d).1) figure2_endpoint_cells.2.2.2.2.2⟩

/-! ## Exact arithmetic and non-entailment checks -/

theorem difference_endpoints :
    f2AdamwMin.reading.lower - f2SgdMin.reading.upper = (-3 / 16 : ℚ) ∧
    f2AdamwMin.reading.upper - f2SgdMin.reading.lower = (1 / 4 : ℚ) ∧
    f2AdamwMin.reading.lower - f2SgdwMin.reading.upper = (-1 / 4 : ℚ) ∧
    f2AdamwMin.reading.upper - f2SgdwMin.reading.lower = (1 / 4 : ℚ) ∧
    List.ofFn normalizationDifferenceLower = [-21 / 32, 0, -5 / 32] ∧
    List.ofFn normalizationDifferenceUpper = [-3 / 32, 7 / 32, 1 / 32] := by
  decide +kernel

/-- The Figure 2 readings do not force even a weak order in either direction,
and do not force equality. -/
theorem figure2_sgd_no_forced_order :
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdMin.reading.Admits qs → qw ≤ qs) ∧
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdMin.reading.Admits qs → qs ≤ qw) ∧
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdMin.reading.Admits qs → qw = qs) := by
  obtain ⟨_, ⟨w0, s0, hw0, hs0, h0⟩, ⟨w1, s1, hw1, hs1, h1⟩, _⟩ :=
    figure2_sgd_undetermined
  exact ⟨fun h => (not_le_of_gt h1) (h w1 s1 hw1 hs1),
    fun h => (not_le_of_gt h0) (h w0 s0 hw0 hs0),
    fun h => (ne_of_lt h0) (h w0 s0 hw0 hs0)⟩

theorem figure2_sgdw_no_forced_order :
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdwMin.reading.Admits qs → qw ≤ qs) ∧
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdwMin.reading.Admits qs → qs ≤ qw) ∧
    (¬ ∀ qw qs : ℚ, f2AdamwMin.reading.Admits qw → f2SgdwMin.reading.Admits qs → qw = qs) := by
  obtain ⟨_, ⟨w0, s0, hw0, hs0, h0⟩, ⟨w1, s1, hw1, hs1, h1⟩, _⟩ :=
    figure2_sgdw_undetermined
  exact ⟨fun h => (not_le_of_gt h1) (h w1 s1 hw1 hs1),
    fun h => (not_le_of_gt h0) (h w0 s0 hw0 hs0),
    fun h => (ne_of_lt h0) (h w0 s0 hw0 hs0)⟩

/-- The 100-epoch weak order cannot be replaced by a strict order or equality. -/
theorem normalization100_no_strict_or_equal :
    (¬ ∀ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 1 a d).Admits (raw a d)) →
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (norm a d)) →
      cifarMinimum raw < cifarMinimum norm) ∧
    (¬ ∀ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 1 a d).Admits (raw a d)) →
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (norm a d)) →
      cifarMinimum norm = cifarMinimum raw) := by
  obtain ⟨⟨r0, n0, hr0, hn0, h0⟩, ⟨r1, n1, hr1, hn1, h1⟩⟩ :=
    normalization100_equal_and_higher
  constructor
  · intro h
    have hlt := h r0 n0 hr0 hn0
    rw [h0] at hlt
    exact (lt_irrefl _) hlt
  · intro h
    exact (ne_of_lt h1) (h r1 n1 hr1 hn1).symm

/-- Both proposed weak orders at 400 epochs fail on admitted complete tables. -/
theorem normalization400_no_forced_order :
    (¬ ∀ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) →
      cifarMinimum norm ≤ cifarMinimum raw) ∧
    (¬ ∀ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) →
      cifarMinimum raw ≤ cifarMinimum norm) ∧
    (¬ ∀ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d)) →
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) →
      cifarMinimum norm = cifarMinimum raw) := by
  obtain ⟨⟨r0, n0, hr0, hn0, h0⟩, ⟨r1, n1, hr1, hn1, h1⟩⟩ :=
    normalization400_both_strict_orders
  exact ⟨fun h => (not_le_of_gt h1) (h r1 n1 hr1 hn1),
    fun h => (not_le_of_gt h0) (h r0 n0 hr0 hn0),
    fun h => (ne_of_lt h0) (h r0 n0 hr0 hn0)⟩

/-- Endpoint tables used as witnesses consist entirely of percentages,
including censored upper endpoints of 100. -/
theorem normalization_endpoint_tables_percent :
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 5),
      0 ≤ (S3Cifar.rawReadings t a d).lower ∧ (S3Cifar.rawReadings t a d).upper ≤ 100) ∧
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 5),
      0 ≤ (S3Cifar.normReadings t a d).lower ∧ (S3Cifar.normReadings t a d).upper ≤ 100) := by
  constructor <;> intro t <;> fin_cases t <;> decide +kernel

end AdamW.ReportedPerformanceComparisonsChecks

#print axioms AdamW.ReportedPerformanceComparisons.figure2_adamw_minus_sgd
#print axioms AdamW.ReportedPerformanceComparisons.figure2_adamw_minus_sgdw
#print axioms AdamW.ReportedPerformanceComparisons.figure2_sgd_undetermined
#print axioms AdamW.ReportedPerformanceComparisons.figure2_sgdw_undetermined
#print axioms AdamW.ReportedPerformanceComparisons.normalization25_difference
#print axioms AdamW.ReportedPerformanceComparisons.normalization100_difference
#print axioms AdamW.ReportedPerformanceComparisons.normalization400_difference
#print axioms AdamW.ReportedPerformanceComparisons.normalization_cifar_forced_orders
#print axioms AdamW.ReportedPerformanceComparisons.reported_normalization_cifar_performance
#print axioms AdamW.ReportedPerformanceComparisons.normalization_difference_endpoints
#print axioms AdamW.ReportedPerformanceComparisons.normalization100_equal_and_higher
#print axioms AdamW.ReportedPerformanceComparisons.normalization400_both_strict_orders
#print axioms AdamW.ReportedPerformanceComparisonsChecks.figure2_minimum_readings_derived
#print axioms AdamW.ReportedPerformanceComparisonsChecks.figure2_sgd_no_forced_order
#print axioms AdamW.ReportedPerformanceComparisonsChecks.figure2_sgdw_no_forced_order
#print axioms AdamW.ReportedPerformanceComparisonsChecks.normalization100_no_strict_or_equal
#print axioms AdamW.ReportedPerformanceComparisonsChecks.normalization400_no_forced_order
