import AdamW.ReportedNormalizationCifar
import AdamW.ReportedSupplement2

/-!
# Performance differences supported by reported finite grids

Figure 2 compares the existing designated AdamW, SGD and SGDW minimum
quantities. Appendix D compares the existing finite minima of complete CIFAR-10
node tables at 25, 100 and 400 epochs. Each reported conclusion retains its
`ReportedHolds` premises and the equality of every consumed value to its
designated quantity. Differences are candidate minus baseline, in percentage
points; negative means lower test error on the evaluated grid.

The Figure 2 intervals cross zero. The normalized-minus-raw CIFAR intervals
are negative at 25 epochs, nonnegative at 100 epochs, and cross zero at 400.
The endpoint witnesses below are admitted tables or interval values, not
historical executions. No tolerance, statistical inference, equivalence of
optimizers, controlled causal effect or population generalization is asserted.
-/

namespace AdamW.ReportedPerformanceComparisons

open AdamW.Execution AdamW.Execution.Paper AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons
open AdamW.ReportedSupplement2 (s3Cells_nonempty le_minimum_of_bound)

/-! ## Figure 2: the existing designated grid-minimum quantities -/

/-- AdamW minus SGD at 100 epochs, with each method's own evaluated grid. -/
theorem figure2_adamw_minus_sgd (adamw sgd : DesignatedRuns)
    (hw : ReportedHolds f2AdamwMin adamw.runs)
    (hs : ReportedHolds f2SgdMin sgd.runs) :
    ∃ qw qs : ℚ, f2AdamwMin.meaning.quantity adamw.runs = some qw ∧
      f2SgdMin.meaning.quantity sgd.runs = some qs ∧
      (-3 / 16 : ℚ) ≤ qw - qs ∧ qw - qs ≤ 1 / 4 := by
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qw, qs, hqw, hqs, by linarith, by linarith⟩

/-- AdamW minus SGDW at 100 epochs, with each method's own evaluated grid. -/
theorem figure2_adamw_minus_sgdw (adamw sgdw : DesignatedRuns)
    (hw : ReportedHolds f2AdamwMin adamw.runs)
    (hs : ReportedHolds f2SgdwMin sgdw.runs) :
    ∃ qw qs : ℚ, f2AdamwMin.meaning.quantity adamw.runs = some qw ∧
      f2SgdwMin.meaning.quantity sgdw.runs = some qs ∧
      (-1 / 4 : ℚ) ≤ qw - qs ∧ qw - qs ≤ 1 / 4 := by
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qw, qs, hqw, hqs, by linarith, by linarith⟩

/-- The Figure 2 AdamW/SGD readings admit both strict orders and equality.
These are interval witnesses only, with no historical-run assertion. -/
theorem figure2_sgd_undetermined :
    orderStatus f2AdamwMin.reading f2SgdMin.reading = .undetermined ∧
    (∃ qw qs : ℚ, f2AdamwMin.reading.Admits qw ∧ f2SgdMin.reading.Admits qs ∧ qw < qs) ∧
    (∃ qw qs : ℚ, f2AdamwMin.reading.Admits qw ∧ f2SgdMin.reading.Admits qs ∧ qs < qw) ∧
    (∃ q : ℚ, f2AdamwMin.reading.Admits q ∧ f2SgdMin.reading.Admits q) := by
  have hb := readings_both_strict_orders f2AdamwMin.reading f2SgdMin.reading
    f2AdamwMin.reading.lower_le_upper f2SgdMin.reading.lower_le_upper
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, hb.1, hb.2, ⟨15 / 4, by decide +kernel, by decide +kernel⟩⟩

/-- The Figure 2 AdamW/SGDW readings also admit both strict orders and equality. -/
theorem figure2_sgdw_undetermined :
    orderStatus f2AdamwMin.reading f2SgdwMin.reading = .undetermined ∧
    (∃ qw qs : ℚ, f2AdamwMin.reading.Admits qw ∧ f2SgdwMin.reading.Admits qs ∧ qw < qs) ∧
    (∃ qw qs : ℚ, f2AdamwMin.reading.Admits qw ∧ f2SgdwMin.reading.Admits qs ∧ qs < qw) ∧
    (∃ q : ℚ, f2AdamwMin.reading.Admits q ∧ f2SgdwMin.reading.Admits q) := by
  have hb := readings_both_strict_orders f2AdamwMin.reading f2SgdwMin.reading
    f2AdamwMin.reading.lower_le_upper f2SgdwMin.reading.lower_le_upper
    (by decide +kernel) (by decide +kernel)
  exact ⟨by decide +kernel, hb.1, hb.2, ⟨15 / 4, by decide +kernel, by decide +kernel⟩⟩

/-! ## CIFAR-10: minima of the six complete existing node tables -/

/-- An abbreviation for the existing minimum over all 30 cells. No new
measurement or selection rule is introduced. -/
abbrev cifarMinimum (score : Fin 6 → Fin 5 → ℚ) : ℚ :=
  minimum Finset.univ (fun c : Fin 6 × Fin 5 => score c.1 c.2) s3Cells_nonempty

/-- Bounds indexed by `S3Cifar.budget`: 25, 100, 400 epochs. -/
def rawMinimumLower : Fin 3 → ℚ := ![213 / 32, 61 / 16, 105 / 32]
def rawMinimumUpper : Fin 3 → ℚ := ![111 / 16, 63 / 16, 27 / 8]
def normMinimumLower : Fin 3 → ℚ := ![201 / 32, 63 / 16, 103 / 32]
def normMinimumUpper : Fin 3 → ℚ := ![105 / 16, 129 / 32, 53 / 16]

/-- Cells attaining the lower and upper endpoint floors; indices refer to each
panel's own coordinate axes. These do not select a historical minimizer. -/
def rawMinimumCell : Fin 3 → Fin 6 × Fin 5 := ![(2, 4), (3, 2), (2, 2)]
def normMinimumCell : Fin 3 → Fin 6 × Fin 5 := ![(2, 2), (2, 2), (4, 2)]

/-- Every raw reading endpoint is bounded below by the indicated floor, attained
at the displayed witness cell. All 30 cells are included at each budget. -/
theorem raw_reading_floors (t : Fin 3) :
    (∀ (a : Fin 6) (d : Fin 5),
      rawMinimumLower t ≤ (S3Cifar.rawReadings t a d).lower ∧
      rawMinimumUpper t ≤ (S3Cifar.rawReadings t a d).upper) ∧
    (S3Cifar.rawReadings t (rawMinimumCell t).1 (rawMinimumCell t).2).lower =
      rawMinimumLower t ∧
    (S3Cifar.rawReadings t (rawMinimumCell t).1 (rawMinimumCell t).2).upper =
      rawMinimumUpper t := by
  fin_cases t <;> decide +kernel

/-- The corresponding complete finite facts for normalized decay. -/
theorem norm_reading_floors (t : Fin 3) :
    (∀ (a : Fin 6) (d : Fin 5),
      normMinimumLower t ≤ (S3Cifar.normReadings t a d).lower ∧
      normMinimumUpper t ≤ (S3Cifar.normReadings t a d).upper) ∧
    (S3Cifar.normReadings t (normMinimumCell t).1 (normMinimumCell t).2).lower =
      normMinimumLower t ∧
    (S3Cifar.normReadings t (normMinimumCell t).1 (normMinimumCell t).2).upper =
      normMinimumUpper t := by
  fin_cases t <;> decide +kernel

private theorem cifar_minimum_bounds (R : Fin 6 → Fin 5 → Reading)
    (score : Fin 6 → Fin 5 → ℚ) (lo hi : ℚ) (cell : Fin 6 × Fin 5)
    (hread : ∀ a d, (R a d).Admits (score a d))
    (hfloor : ∀ a d, lo ≤ (R a d).lower)
    (hcell : (R cell.1 cell.2).upper = hi) :
    lo ≤ cifarMinimum score ∧ cifarMinimum score ≤ hi := by
  constructor
  · exact le_minimum_of_bound _ _ _ fun c _ => (hfloor c.1 c.2).trans (hread c.1 c.2).1
  · calc
      cifarMinimum score ≤ score cell.1 cell.2 :=
        minimum_le _ _ _ (Finset.mem_univ cell)
      _ ≤ (R cell.1 cell.2).upper := (hread cell.1 cell.2).2
      _ = hi := hcell

/-- Raw-grid minimum bounds derived from node readings. At 100 epochs this
reuses the existing `ReportedSupplement2.s3_minimum_bounds`. -/
theorem raw_minimum_bounds (t : Fin 3) (score : Fin 6 → Fin 5 → ℚ)
    (hread : ∀ a d, (S3Cifar.rawReadings t a d).Admits (score a d)) :
    rawMinimumLower t ≤ cifarMinimum score ∧ cifarMinimum score ≤ rawMinimumUpper t := by
  by_cases ht : t = 1
  · subst t
    exact AdamW.ReportedSupplement2.s3_minimum_bounds score hread
  · exact cifar_minimum_bounds (S3Cifar.rawReadings t) score _ _ (rawMinimumCell t)
      hread (fun a d => ((raw_reading_floors t).1 a d).1) (raw_reading_floors t).2.2

/-- Normalized-grid minimum bounds derived from all node readings. -/
theorem norm_minimum_bounds (t : Fin 3) (score : Fin 6 → Fin 5 → ℚ)
    (hread : ∀ a d, (S3Cifar.normReadings t a d).Admits (score a d)) :
    normMinimumLower t ≤ cifarMinimum score ∧ cifarMinimum score ≤ normMinimumUpper t :=
  cifar_minimum_bounds (S3Cifar.normReadings t) score _ _ (normMinimumCell t)
    hread (fun a d => ((norm_reading_floors t).1 a d).1) (norm_reading_floors t).2.2

/-- Normalized minus raw, in percentage points, at 25, 100 and 400 epochs. -/
def normalizationDifferenceLower : Fin 3 → ℚ := ![-21 / 32, 0, -5 / 32]
def normalizationDifferenceUpper : Fin 3 → ℚ := ![-3 / 32, 7 / 32, 1 / 32]

theorem normalization_difference_endpoints_arithmetic (t : Fin 3) :
    normMinimumLower t - rawMinimumUpper t = normalizationDifferenceLower t ∧
    normMinimumUpper t - rawMinimumLower t = normalizationDifferenceUpper t := by
  fin_cases t <;> decide +kernel

/-- Difference bounds for every pair of tables admitted by the complete
raw and normalized readings at the same budget. The evaluated grids differ. -/
theorem normalization_cifar_minimum_bounds (t : Fin 3) (raw norm : Fin 6 → Fin 5 → ℚ)
    (hr : ∀ a d, (S3Cifar.rawReadings t a d).Admits (raw a d))
    (hn : ∀ a d, (S3Cifar.normReadings t a d).Admits (norm a d)) :
    normalizationDifferenceLower t ≤ cifarMinimum norm - cifarMinimum raw ∧
    cifarMinimum norm - cifarMinimum raw ≤ normalizationDifferenceUpper t := by
  obtain ⟨rl, ru⟩ := raw_minimum_bounds t raw hr
  obtain ⟨nl, nu⟩ := norm_minimum_bounds t norm hn
  rw [← (normalization_difference_endpoints_arithmetic t).1,
    ← (normalization_difference_endpoints_arithmetic t).2]
  exact ⟨sub_le_sub nl ru, sub_le_sub nu rl⟩

/-- The 25-epoch normalized-minus-raw endpoint, in percentage points. -/
theorem normalization25_difference (raw norm : Fin 6 → Fin 5 → ℚ)
    (hr : ∀ a d, (S3Cifar.rawReadings 0 a d).Admits (raw a d))
    (hn : ∀ a d, (S3Cifar.normReadings 0 a d).Admits (norm a d)) :
    (-21 / 32 : ℚ) ≤ cifarMinimum norm - cifarMinimum raw ∧
      cifarMinimum norm - cifarMinimum raw ≤ -3 / 32 :=
  normalization_cifar_minimum_bounds 0 raw norm hr hn

/-- The 100-epoch normalized-minus-raw endpoint, in percentage points. -/
theorem normalization100_difference (raw norm : Fin 6 → Fin 5 → ℚ)
    (hr : ∀ a d, (S3Cifar.rawReadings 1 a d).Admits (raw a d))
    (hn : ∀ a d, (S3Cifar.normReadings 1 a d).Admits (norm a d)) :
    (0 : ℚ) ≤ cifarMinimum norm - cifarMinimum raw ∧
      cifarMinimum norm - cifarMinimum raw ≤ 7 / 32 :=
  normalization_cifar_minimum_bounds 1 raw norm hr hn

/-- The 400-epoch normalized-minus-raw endpoint, in percentage points. -/
theorem normalization400_difference (raw norm : Fin 6 → Fin 5 → ℚ)
    (hr : ∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d))
    (hn : ∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) :
    (-5 / 32 : ℚ) ≤ cifarMinimum norm - cifarMinimum raw ∧
      cifarMinimum norm - cifarMinimum raw ≤ 1 / 32 :=
  normalization_cifar_minimum_bounds 2 raw norm hr hn

/-- Forced signs: normalized is strictly lower at 25 epochs and cannot be
lower at 100 epochs. No strict order at 400 epochs is asserted. -/
theorem normalization_cifar_forced_orders (raw norm : Fin 3 → Fin 6 → Fin 5 → ℚ)
    (hr : ∀ t a d, (S3Cifar.rawReadings t a d).Admits (raw t a d))
    (hn : ∀ t a d, (S3Cifar.normReadings t a d).Admits (norm t a d)) :
    cifarMinimum (norm 0) < cifarMinimum (raw 0) ∧
    cifarMinimum (raw 1) ≤ cifarMinimum (norm 1) := by
  have h25 : cifarMinimum (norm 0) - cifarMinimum (raw 0) ≤ (-3 / 32 : ℚ) :=
    (normalization_cifar_minimum_bounds 0 (raw 0) (norm 0) (hr 0) (hn 0)).2
  have h100 : (0 : ℚ) ≤ cifarMinimum (norm 1) - cifarMinimum (raw 1) :=
    (normalization_cifar_minimum_bounds 1 (raw 1) (norm 1) (hr 1) (hn 1)).1
  constructor <;> linarith

/-- Conditional historical reading of the six CIFAR panels. Every score
remains equal to the existing designated node quantity. All 30 cells of each
panel enter the minimum; the 180 reported node premises do not assume any
minimum, comparison, historical execution or optimizer effect. -/
theorem reported_normalization_cifar_performance (raw norm : Fin 3 → DesignatedRuns)
    (hr : ∀ t a d, ReportedHolds (S3Cifar.rawObservation t a d) (raw t).runs)
    (hn : ∀ t a d, ReportedHolds (S3Cifar.normObservation t a d) (norm t).runs) :
    ∃ rawScore normScore : Fin 3 → Fin 6 → Fin 5 → ℚ,
      (∀ t a d, (S3Cifar.rawObservation t a d).meaning.quantity (raw t).runs =
        some (rawScore t a d) ∧ (S3Cifar.rawReadings t a d).Admits (rawScore t a d)) ∧
      (∀ t a d, (S3Cifar.normObservation t a d).meaning.quantity (norm t).runs =
        some (normScore t a d) ∧ (S3Cifar.normReadings t a d).Admits (normScore t a d)) ∧
      (∀ t, normalizationDifferenceLower t ≤
          cifarMinimum (normScore t) - cifarMinimum (rawScore t) ∧
        cifarMinimum (normScore t) - cifarMinimum (rawScore t) ≤
          normalizationDifferenceUpper t) ∧
      cifarMinimum (normScore 0) < cifarMinimum (rawScore 0) ∧
      cifarMinimum (rawScore 1) ≤ cifarMinimum (normScore 1) := by
  obtain ⟨rawScore, hraw⟩ := AdamW.ReportedNormalizationCifar.tables_of_reportedHolds
    S3Cifar.rawObservation raw hr
  obtain ⟨normScore, hnorm⟩ := AdamW.ReportedNormalizationCifar.tables_of_reportedHolds
    S3Cifar.normObservation norm hn
  have hra : ∀ t a d, (S3Cifar.rawReadings t a d).Admits (rawScore t a d) := by
    intro t a d
    have h := (hraw t a d).2
    rw [S3Cifar.rawObservation_reading] at h
    exact h
  have hna : ∀ t a d, (S3Cifar.normReadings t a d).Admits (normScore t a d) :=
    fun t a d => (hnorm t a d).2
  exact ⟨rawScore, normScore,
    fun t a d => ⟨(hraw t a d).1, hra t a d⟩,
    fun t a d => ⟨(hnorm t a d).1, hna t a d⟩,
    fun t => normalization_cifar_minimum_bounds t (rawScore t) (normScore t) (hra t) (hna t),
    normalization_cifar_forced_orders rawScore normScore hra hna⟩

/-! ## Admitted endpoint tables, without historical realizability -/

private theorem cifar_minimum_eq_of_floor (score : Fin 6 → Fin 5 → ℚ)
    (q : ℚ) (cell : Fin 6 × Fin 5) (hfloor : ∀ a d, q ≤ score a d)
    (hcell : score cell.1 cell.2 = q) : cifarMinimum score = q := by
  apply le_antisymm
  · calc
      cifarMinimum score ≤ score cell.1 cell.2 :=
        minimum_le _ _ _ (Finset.mem_univ cell)
      _ = q := hcell
  · exact le_minimum_of_bound _ _ _ fun c _ => hfloor c.1 c.2

/-- Both raw minimum bounds are attained by admitted endpoint tables. -/
theorem raw_endpoint_minima (t : Fin 3) :
    cifarMinimum (fun a d => (S3Cifar.rawReadings t a d).lower) = rawMinimumLower t ∧
    cifarMinimum (fun a d => (S3Cifar.rawReadings t a d).upper) = rawMinimumUpper t :=
  ⟨cifar_minimum_eq_of_floor _ _ (rawMinimumCell t)
      (fun a d => ((raw_reading_floors t).1 a d).1) (raw_reading_floors t).2.1,
    cifar_minimum_eq_of_floor _ _ (rawMinimumCell t)
      (fun a d => ((raw_reading_floors t).1 a d).2) (raw_reading_floors t).2.2⟩

/-- Both normalized minimum bounds are attained by admitted endpoint tables. -/
theorem norm_endpoint_minima (t : Fin 3) :
    cifarMinimum (fun a d => (S3Cifar.normReadings t a d).lower) = normMinimumLower t ∧
    cifarMinimum (fun a d => (S3Cifar.normReadings t a d).upper) = normMinimumUpper t :=
  ⟨cifar_minimum_eq_of_floor _ _ (normMinimumCell t)
      (fun a d => ((norm_reading_floors t).1 a d).1) (norm_reading_floors t).2.1,
    cifar_minimum_eq_of_floor _ _ (normMinimumCell t)
      (fun a d => ((norm_reading_floors t).1 a d).2) (norm_reading_floors t).2.2⟩

/-- Both difference bounds are attained within the existing reading constraints.
The witnesses assign endpoints to all 60 cells, without asserting any execution. -/
theorem normalization_difference_endpoints (t : Fin 3) :
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings t a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings t a d).Admits (norm a d)) ∧
      cifarMinimum norm - cifarMinimum raw = normalizationDifferenceLower t) ∧
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings t a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings t a d).Admits (norm a d)) ∧
      cifarMinimum norm - cifarMinimum raw = normalizationDifferenceUpper t) := by
  constructor
  · refine ⟨fun a d => (S3Cifar.rawReadings t a d).upper,
      fun a d => (S3Cifar.normReadings t a d).lower,
      fun a d => ⟨(S3Cifar.rawReadings t a d).lower_le_upper, le_rfl⟩,
      fun a d => ⟨le_rfl, (S3Cifar.normReadings t a d).lower_le_upper⟩, ?_⟩
    rw [(norm_endpoint_minima t).1, (raw_endpoint_minima t).2]
    exact (normalization_difference_endpoints_arithmetic t).1
  · refine ⟨fun a d => (S3Cifar.rawReadings t a d).lower,
      fun a d => (S3Cifar.normReadings t a d).upper,
      fun a d => ⟨le_rfl, (S3Cifar.rawReadings t a d).lower_le_upper⟩,
      fun a d => ⟨(S3Cifar.normReadings t a d).lower_le_upper, le_rfl⟩, ?_⟩
    rw [(norm_endpoint_minima t).2, (raw_endpoint_minima t).1]
    exact (normalization_difference_endpoints_arithmetic t).2

/-- At 100 epochs equality and a strictly higher normalized minimum are both
admitted. Thus nonnegativity cannot be strengthened to strict positivity or
equality using these readings alone. -/
theorem normalization100_equal_and_higher :
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 1 a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (norm a d)) ∧
      cifarMinimum norm = cifarMinimum raw) ∧
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 1 a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings 1 a d).Admits (norm a d)) ∧
      cifarMinimum raw < cifarMinimum norm) := by
  obtain ⟨r0, n0, hr0, hn0, h0⟩ := (normalization_difference_endpoints 1).1
  obtain ⟨r1, n1, hr1, hn1, h1⟩ := (normalization_difference_endpoints 1).2
  change cifarMinimum n0 - cifarMinimum r0 = (0 : ℚ) at h0
  change cifarMinimum n1 - cifarMinimum r1 = (7 / 32 : ℚ) at h1
  exact ⟨⟨r0, n0, hr0, hn0, sub_eq_zero.mp h0⟩, ⟨r1, n1, hr1, hn1, by linarith⟩⟩

/-- At 400 epochs both strict orders of the grid minima are admitted. -/
theorem normalization400_both_strict_orders :
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) ∧
      cifarMinimum norm < cifarMinimum raw) ∧
    (∃ raw norm : Fin 6 → Fin 5 → ℚ,
      (∀ a d, (S3Cifar.rawReadings 2 a d).Admits (raw a d)) ∧
      (∀ a d, (S3Cifar.normReadings 2 a d).Admits (norm a d)) ∧
      cifarMinimum raw < cifarMinimum norm) := by
  obtain ⟨r0, n0, hr0, hn0, h0⟩ := (normalization_difference_endpoints 2).1
  obtain ⟨r1, n1, hr1, hn1, h1⟩ := (normalization_difference_endpoints 2).2
  change cifarMinimum n0 - cifarMinimum r0 = (-5 / 32 : ℚ) at h0
  change cifarMinimum n1 - cifarMinimum r1 = (1 / 32 : ℚ) at h1
  exact ⟨⟨r0, n0, hr0, hn0, by linarith⟩, ⟨r1, n1, hr1, hn1, by linarith⟩⟩

end AdamW.ReportedPerformanceComparisons
