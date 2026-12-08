import AdamW.ReportedSurface

/-!
Synthetic checks of the reported-surface tests. No table below is read from a paper
figure and no value is evidence; the numbers only exercise the definitions, including
their failure cases. Every check is closed by the kernel (`decide +kernel`) or by
ordinary proof terms.
-/

namespace AdamW.ReportedSurfaceChecks

open AdamW.ReportedSurface AdamW.Execution AdamW.ExperimentComparisons

private def pointReading (q : ℚ) : Reading := .figure q q (le_refl q) "synthetic"

private def intervalReading (lower upper : ℚ) (h : lower ≤ upper) : Reading :=
  .figure lower upper h "synthetic"

/-! ### A single uncertain cell -/

/-- One learning rate, one decay, and a reading of positive width. -/
private def singleCell : ReadingTable 1 1 := fun _ _ => intervalReading 0 1 (by norm_num)

/-- The only decay is optimal in every admitted table, so it passes the robustness test
at tolerance zero although its reading has width 1. Comparing the upper end of the cell
with its own lower end would reject it: the self-comparison cancels instead. -/
theorem singleton_cell_always_optimal :
    RobustlyNear singleCell 0 0 0 ∧
      (∀ score : ScoreTable 1 1, Admitted singleCell score →
        (0 : Fin 1) ∈ sliceNear score 0 0) ∧
      robustThreshold singleCell 0 0 = 0 ∧
      ¬ (singleCell 0 0).upper ≤ (singleCell 0 0).lower + 0 := by
  have hrobust : RobustlyNear singleCell 0 0 0 := by decide +kernel
  exact ⟨hrobust, (robustlyNear_iff singleCell 0 0 0).mp hrobust, by decide +kernel,
    by decide +kernel⟩

/-! ### Ties -/

/-- Exact values 1, 1, 2 at one learning rate. -/
private def tiedScore : ScoreTable 1 3 := fun _ d => if d = 2 then 2 else 1

/-- The same values read as point intervals. -/
private def tiedPoints : ReadingTable 1 3 := fun a d => pointReading (tiedScore a d)

/-- Both tied decays are minimizers and stay in every near-optimal set; read as point
intervals, both pass the robustness test at tolerance zero. -/
theorem ties_retained :
    sliceNear tiedScore 0 0 = {0, 1} ∧
      minimizers Finset.univ (tiedScore 0) = {0, 1} ∧
      sliceNear tiedScore 0 1 = Finset.univ ∧
      robustNear tiedPoints 0 0 = {0, 1} ∧
      possibleNear tiedPoints 0 0 = {0, 1} := by
  decide +kernel

/-! ### Possible but not guaranteed -/

/-- Overlapping readings [0, 2] and [1, 3] at one learning rate. -/
private def overlap : ReadingTable 1 2 := fun _ d =>
  if d = 0 then intervalReading 0 2 (by norm_num) else intervalReading 1 3 (by norm_num)

/-- Each decay can be optimal and none is guaranteed. Decay 1 is optimal in the admitted
table favoring it and loses in the one disfavoring it; decay 0 becomes guaranteed from
tolerance 1 on. -/
theorem possible_not_guaranteed :
    possibleNear overlap 0 0 = Finset.univ ∧ robustNear overlap 0 0 = ∅ ∧
      (1 : Fin 2) ∈ sliceNear (favoring overlap 1) 0 0 ∧
      (1 : Fin 2) ∉ sliceNear (disfavoring overlap 1) 0 0 ∧
      possibleThreshold overlap 0 1 = 0 ∧ robustThreshold overlap 0 1 = 3 ∧
      robustThreshold overlap 0 0 = 1 ∧ robustNear overlap 0 1 = {0} := by
  decide +kernel

/-- Membership of decay 1 at every rational tolerance, determined by its two thresholds;
no tolerance is chosen. -/
theorem overlap_every_tolerance (ε : ℚ) :
    (PossiblyNear overlap 0 ε 1 ↔ 0 ≤ ε) ∧ (RobustlyNear overlap 0 ε 1 ↔ 3 ≤ ε) := by
  have hp : possibleThreshold overlap 0 1 = 0 := by decide +kernel
  have hr : robustThreshold overlap 0 1 = 3 := by decide +kernel
  rw [possiblyNear_iff_threshold, robustlyNear_iff_threshold, hp, hr]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- In every admitted table the excess error of decay 1 lies in [0, 3], and both ends
are attained by admitted tables. -/
theorem overlap_excess_range :
    (∀ score : ScoreTable 1 2, Admitted overlap score →
        0 ≤ excessAt score 0 1 ∧ excessAt score 0 1 ≤ 3) ∧
      excessAt (favoring overlap 1) 0 1 = 0 ∧ excessAt (disfavoring overlap 1) 0 1 = 3 := by
  have hp : possibleThreshold overlap 0 1 = 0 := by decide +kernel
  have hr : robustThreshold overlap 0 1 = 3 := by decide +kernel
  refine ⟨fun score hadm => ⟨?_, ?_⟩, ?_, ?_⟩
  · linarith [possibleThreshold_le_excessAt hadm 0 1]
  · linarith [excessAt_le_robustThreshold hadm 0 1]
  · rw [excessAt_favoring, hp]
  · rw [excessAt_disfavoring, hr]

/-- Every admitted table has an optimal decay, yet no decay is optimal in every admitted
table: the guarantee is not a per-table choice. -/
theorem each_table_optimum_but_no_guaranteed_decay :
    (∀ score : ScoreTable 1 2, Admitted overlap score → (sliceNear score 0 0).Nonempty) ∧
      robustNear overlap 0 0 = ∅ :=
  ⟨fun score _ => sliceNear_nonempty score 0 le_rfl (by norm_num), by decide +kernel⟩

/-- Both decays are possible at tolerance zero, and one admitted table makes them optimal
together, tied at 2. -/
theorem possible_decays_jointly_realized :
    sliceNear (realizingPossible overlap 0) 0 0 = Finset.univ ∧
      realizingPossible overlap 0 0 0 = 2 ∧ realizingPossible overlap 0 0 1 = 2 := by
  decide +kernel

/-! ### Disjoint possible optima -/

/-- Rate 0 favors decay 0 and rate 1 favors decay 1, with separated readings. -/
private def crossing : ReadingTable 2 2 := fun a d =>
  if a = 0 then
    (if d = 0 then intervalReading 0 1 (by norm_num) else intervalReading 2 3 (by norm_num))
  else
    (if d = 0 then intervalReading 2 3 (by norm_num) else intervalReading 0 1 (by norm_num))

/-- Each rate has a possible optimum, but the possible sets are disjoint: no admitted
table has a decay that is an exact minimizer at both rates, and no decay passes the
all-rate possibility test. Choices possible at separate rates are not a common choice. -/
theorem disjoint_possible_optima :
    possibleNear crossing 0 0 = {0} ∧ possibleNear crossing 1 0 = {1} ∧
      possibleCommon crossing Finset.univ 0 = ∅ ∧
      ∀ score : ScoreTable 2 2, Admitted crossing score →
        ¬ ∃ d : Fin 2, ∀ a ∈ (Finset.univ : Finset (Fin 2)),
          d ∈ minimizers Finset.univ (score a) := by
  have h0 : possibleNear crossing 0 0 = {0} := by decide +kernel
  have h1 : possibleNear crossing 1 0 = {1} := by decide +kernel
  refine ⟨h0, h1, by decide +kernel, fun score hadm => ?_⟩
  refine no_common_minimizer_of_disjoint hadm (Finset.mem_univ 0) (Finset.mem_univ 1) ?_
  rw [h0, h1]
  exact Finset.disjoint_singleton.mpr (by decide)

/-! ### Joint attainability for a fixed decay -/

/-- Decay 0 is possible at both rates, without being guaranteed at rate 0. -/
private def jointTable : ReadingTable 2 2 := fun a d =>
  if a = 0 then
    (if d = 0 then intervalReading 0 2 (by norm_num) else intervalReading 1 3 (by norm_num))
  else
    (if d = 0 then intervalReading 1 4 (by norm_num) else intervalReading 2 3 (by norm_num))

/-- One admitted table, the one favoring decay 0, makes it optimal at both rates at once;
the all-rate robustness test still fails. -/
theorem fixed_decay_joint :
    (0 : Fin 2) ∈ possibleCommon jointTable Finset.univ 0 ∧
      (0 : Fin 2) ∈ commonNear (favoring jointTable 0) Finset.univ 0 ∧
      (0 : Fin 2) ∉ robustCommon jointTable Finset.univ 0 := by
  decide +kernel

/-! ### Negative tolerance and empty axes -/

/-- Two decays with the same wide reading [0, 4] at one learning rate. -/
private def wide : ReadingTable 1 2 := fun _ _ => intervalReading 0 4 (by norm_num)

/-- At tolerance -1 nothing passes either test and no exact table has a near-optimal
decay, although comparing lower ends with upper ends, the self-comparison included,
would pass for every pair. At tolerance 0 both decays are possible and neither is
robust. -/
theorem negative_tolerance :
    possibleNear wide 0 (-1) = ∅ ∧ robustNear wide 0 (-1) = ∅ ∧
      possibleCommon wide Finset.univ (-1) = ∅ ∧
      (∀ d e : Fin 2, (wide 0 d).lower ≤ (wide 0 e).upper + -1) ∧
      (∀ score : ScoreTable 1 2, sliceNear score 0 (-1) = ∅) ∧
      possibleNear wide 0 0 = Finset.univ ∧ robustNear wide 0 0 = ∅ := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    fun score => nearOptimal_of_neg _ _ (by norm_num), by decide +kernel, by decide +kernel⟩

/-- Without decays every set is empty and no slice has a minimum value. -/
theorem empty_decays (table : ReadingTable 2 0) (score : ScoreTable 2 0) :
    sliceNear score 1 0 = ∅ ∧ possibleNear table 1 0 = ∅ ∧ robustNear table 1 0 = ∅ ∧
      minimumValue Finset.univ (score 1) = none :=
  no_decays table score 1 0

/-- Without declared rates every decay passes every all-rate test vacuously, even at a
negative tolerance, whereas a nonempty declared set gives the empty set there. A table
without learning-rate indices has no nonempty declared set. -/
theorem empty_rates (table : ReadingTable 0 3) (score : ScoreTable 0 3) :
    commonNear score ∅ (-1) = Finset.univ ∧ possibleCommon table ∅ (-1) = Finset.univ ∧
      robustCommon table ∅ (-1) = Finset.univ ∧
      (∀ declared : Finset (Fin 0), ¬ declared.Nonempty) ∧
      possibleCommon wide Finset.univ (-1) = ∅ := by
  refine ⟨(empty_declared table score (-1)).1, (empty_declared table score (-1)).2.1,
    (empty_declared table score (-1)).2.2, ?_, by decide +kernel⟩
  rintro declared ⟨a, -⟩
  exact a.elim0

/-! ### Same global minimum, different slices -/

/-- Rate 0 has values 1, 3, 3 and rate 1 has values 2, 2, 5. -/
private def sharedFirst : ScoreTable 2 3 := fun a d =>
  if a = 0 then (if d = 0 then 1 else 3) else (if d = 2 then 5 else 2)

/-- Rate 0 has values 1, 3, 3 and rate 1 has values 5, 2, 2. -/
private def sharedSecond : ScoreTable 2 3 := fun a d =>
  if a = 0 then (if d = 0 then 1 else 3) else (if d = 0 then 5 else 2)

/-- The full-grid minimum and its unique minimizing cell agree, but decay 0 is optimal at
both rates in the first table and loses 3 at rate 1 in the second. -/
theorem same_global_minimum_different_slices :
    minimumValue Finset.univ (fun c : Fin 2 × Fin 3 => sharedFirst c.1 c.2) = some 1 ∧
      minimumValue Finset.univ (fun c : Fin 2 × Fin 3 => sharedSecond c.1 c.2) = some 1 ∧
      minimizers Finset.univ (fun c : Fin 2 × Fin 3 => sharedFirst c.1 c.2) = {(0, 0)} ∧
      minimizers Finset.univ (fun c : Fin 2 × Fin 3 => sharedSecond c.1 c.2) = {(0, 0)} ∧
      sliceNear sharedFirst 1 0 = {0, 1} ∧ sliceNear sharedSecond 1 0 = {1, 2} ∧
      commonNear sharedFirst Finset.univ 0 = {0} ∧
      commonNear sharedSecond Finset.univ 0 = ∅ ∧
      excessAt sharedFirst 1 0 = 0 ∧ excessAt sharedSecond 1 0 = 3 := by
  decide +kernel

/-- The largest loss of decay 0 over both rates is 0 in the first table and 3 in the
second. -/
theorem same_global_minimum_different_max_excess :
    maxExcess sharedFirst Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 = 0 ∧
      maxExcess sharedSecond Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 = 3 := by
  constructor
  · apply le_antisymm
    · exact (mem_commonNear_iff_maxExcess sharedFirst Finset.univ ⟨0, Finset.mem_univ 0⟩
        0 0).mp (by decide +kernel)
    · exact le_trans (excessAt_nonneg sharedFirst 0 0)
        (Finset.le_sup' (fun a => excessAt sharedFirst a 0) (Finset.mem_univ 0))
  · apply le_antisymm
    · exact (mem_commonNear_iff_maxExcess sharedSecond Finset.univ ⟨0, Finset.mem_univ 0⟩
        3 0).mp (by decide +kernel)
    · have hrate : excessAt sharedSecond 1 0 = 3 := by decide +kernel
      calc (3 : ℚ) = excessAt sharedSecond 1 0 := hrate.symm
        _ ≤ maxExcess sharedSecond Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 :=
          Finset.le_sup' (fun a => excessAt sharedSecond a 0) (Finset.mem_univ 1)

/-! ### A changed cell that is not minimal -/

/-- Values 0, 1, 5 at one learning rate. -/
private def beforeChange : ScoreTable 1 3 := fun _ d =>
  if d = 0 then 0 else if d = 1 then 1 else 5

/-- The same values except decay 1, changed from 1 to 2. -/
private def afterChange : ScoreTable 1 3 := fun _ d =>
  if d = 0 then 0 else if d = 1 then 2 else 5

/-- The values before the change, read as point intervals. -/
private def beforePoints : ReadingTable 1 3 := fun a d => pointReading (beforeChange a d)

/-- The values after the change, read as point intervals. -/
private def afterPoints : ReadingTable 1 3 := fun a d => pointReading (afterChange a d)

/-- The minimum value and the minimizer set are unchanged, yet decay 1 leaves the set of
decays within 1 of the minimum; read as point intervals, it leaves the possible set at
that tolerance. -/
theorem nonminimal_cell_changes_membership :
    minimumValue Finset.univ (beforeChange 0) = some 0 ∧
      minimumValue Finset.univ (afterChange 0) = some 0 ∧
      minimizers Finset.univ (beforeChange 0) = {0} ∧
      minimizers Finset.univ (afterChange 0) = {0} ∧
      sliceNear beforeChange 0 1 = {0, 1} ∧ sliceNear afterChange 0 1 = {0} ∧
      excessAt beforeChange 0 1 = 1 ∧ excessAt afterChange 0 1 = 2 ∧
      possibleNear beforePoints 0 1 = {0, 1} ∧ possibleNear afterPoints 0 1 = {0} := by
  decide +kernel

/-! ### Fixed decays of two tables -/

/-- Keeping decay 0 of `tiedPoints` loses strictly less than keeping either decay of
`crossing`, in every pair of admitted tables: the largest robustness threshold of the
first is at most 0, while every decay of the second fails the all-rate possibility test
at tolerance 1/2. The two synthetic tables share no measurement meaning. -/
theorem fixed_decay_comparison_across_tables (score₁ : ScoreTable 1 3)
    (score₂ : ScoreTable 2 2) (h₁ : Admitted tiedPoints score₁)
    (h₂ : Admitted crossing score₂) (e : Fin 2) :
    maxExcess score₁ Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 <
      maxExcess score₂ Finset.univ ⟨0, Finset.mem_univ 0⟩ e := by
  have hfirst : maxRobustThreshold tiedPoints Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 ≤ 0 :=
    (mem_robustCommon_iff_max tiedPoints Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 0).mp
      (by decide +kernel)
  have hempty : possibleCommon crossing Finset.univ (1 / 2) = ∅ := by decide +kernel
  have hsecond : ¬ maxPossibleThreshold crossing Finset.univ ⟨0, Finset.mem_univ 0⟩ e ≤
      1 / 2 := by
    intro hle
    have hmem := (mem_possibleCommon_iff_max crossing Finset.univ ⟨0, Finset.mem_univ 0⟩
      (1 / 2) e).mpr hle
    rw [hempty] at hmem
    exact Finset.notMem_empty e hmem
  have hsep : maxRobustThreshold tiedPoints Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 <
      maxPossibleThreshold crossing Finset.univ ⟨0, Finset.mem_univ 0⟩ e := by
    have hhalf := not_le.mp hsecond
    linarith
  exact (maxExcess_lt_for_admitted_iff tiedPoints crossing Finset.univ ⟨0, Finset.mem_univ 0⟩
    Finset.univ ⟨0, Finset.mem_univ 0⟩ 0 e).mpr hsep score₁ score₂ h₁ h₂

end AdamW.ReportedSurfaceChecks
