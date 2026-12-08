import AdamW.TerminalReports

/-!
Synthetic finite inputs for the terminal reports. They exercise ties, empty
and missing entries and reversed orders, and show that each report retains
quantities from which different readings of a qualitative word would follow,
without selecting one. None of these values is a measurement from the paper.
-/

namespace AdamW.TerminalReports.Checks

open ExperimentComparisons ExperimentDesign ExperimentSelection MatchedLoss
open ExperimentComparisons.Examples (evaluation predictions plan)
open ExperimentDesign.Examples (grid finalDesign)

/-! ### Sign counts -/

theorem sign_counts_example :
    signCounts (Finset.univ : Finset (Fin 4))
      (fun i => if i = 0 then -1 else if i = 1 then 0 else if i = 2 then 2 else -3) =
        ⟨2, 1, 1⟩ := by
  decide +kernel

/-! ### Matched training loss at every tolerance -/

section Tolerance

open MatchedLoss.Examples (baseline candidate)

/-- Baseline losses 1 and 2, candidate losses 5/4: thresholds 1/4 and 3/4.
At threshold 1/4 both test-difference signs occur together. -/
theorem tolerance_thresholds :
    (eligiblePairs baseline candidate).card = 8 ∧
    firstMatchingTolerance baseline candidate = some (1 / 4) ∧
    firstImprovingTolerance baseline candidate .top1 = some (1 / 4) ∧
    firstNonImprovingTolerance baseline candidate .top1 = some (1 / 4) := by
  decide +kernel

theorem tolerance_sign_counts :
    toleranceSignCounts baseline candidate .top1 0 = ⟨0, 0, 0⟩ ∧
    toleranceSignCounts baseline candidate .top1 (1 / 4) = ⟨2, 0, 2⟩ ∧
    toleranceSignCounts baseline candidate .top1 (1 / 2) = ⟨2, 0, 2⟩ ∧
    toleranceSignCounts baseline candidate .top1 (3 / 4) = ⟨2, 0, 6⟩ ∧
    toleranceSignCounts baseline candidate .top1 (-1) = ⟨0, 0, 0⟩ := by
  decide +kernel

theorem tolerance_table_rows :
    (((0, 0, 0), (1, 0, 1)), (1 / 4 : ℚ), (1 / 4 : ℚ)) ∈ toleranceTable baseline candidate .top1 ∧
    (((0, 0, 1), (0, 0, 0)), (3 / 4 : ℚ), (1 / 4 : ℚ)) ∈ toleranceTable baseline candidate .top1 ∧
    (((0, 0, 0), (0, 0, 0)), (1 / 4 : ℚ), (-(1 / 4) : ℚ)) ∈
      toleranceTable baseline candidate .top1 ∧
    (toleranceTable baseline candidate .top1).card = 8 := by
  refine ⟨(mem_toleranceTable_iff _ _ _ _ _ _).mpr
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    (mem_toleranceTable_iff _ _ _ _ _ _).mpr
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩,
    (mem_toleranceTable_iff _ _ _ _ _ _).mpr
      ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩, ?_⟩
  rw [toleranceTable_card]
  decide +kernel

/-- One candidate configuration only, with every eligible checkpoint retained. -/
def selectedCandidate : ComparisonSide evaluation 2 1 2 :=
  { candidate with configurations := {(0, 0)} }

theorem restricted_interval :
    firstMatchingTolerance baseline selectedCandidate = some (1 / 4) ∧
    firstNonImprovingTolerance baseline selectedCandidate .top1 = some (3 / 4) ∧
    toleranceSignCounts baseline selectedCandidate .top1 (1 / 2) = ⟨2, 0, 0⟩ ∧
    toleranceSignCounts baseline selectedCandidate .top1 (3 / 4) = ⟨2, 0, 2⟩ := by
  decide +kernel

/-- Every tolerance from 1/4, included, to 3/4, excluded, matches some pair and
only improving pairs. The report states this interval; it chooses no tolerance. -/
theorem restricted_all_improve (tolerance : ℚ) (low : 1 / 4 ≤ tolerance)
    (high : tolerance < 3 / 4) :
    (matchedPairs baseline selectedCandidate tolerance).Nonempty ∧
      ∀ pair ∈ matchedPairs baseline selectedCandidate tolerance,
        matchedTestDifference baseline selectedCandidate .top1 pair < 0 := by
  obtain ⟨earliest, nonImproving, -, -⟩ := restricted_interval
  apply (all_matched_improve_iff baseline selectedCandidate .top1 tolerance).mpr
  refine ⟨⟨1 / 4, earliest, low⟩, ?_⟩
  intro m hm
  rw [nonImproving] at hm
  have same := Option.some.inj hm
  subst same
  exact high

theorem restricted_not_all_at_upper_end :
    ¬ ((matchedPairs baseline selectedCandidate (3 / 4)).Nonempty ∧
      ∀ pair ∈ matchedPairs baseline selectedCandidate (3 / 4),
        matchedTestDifference baseline selectedCandidate .top1 pair < 0) := by
  rw [all_matched_improve_iff]
  rintro ⟨-, below⟩
  exact (lt_irrefl _) (below (3 / 4) restricted_interval.2.1)

end Tolerance

/-! ### Schedule orders induced by best errors -/

section Schedules

/-- The candidate order and the baseline order of three schedules disagree. -/
def disagreeingTable : Fin 3 → ℚ × ℚ := fun σ =>
  if σ = 0 then (2 / 5, 1 / 5) else if σ = 1 then (3 / 10, 1 / 4) else (8 / 25, 3 / 10)

theorem orders_disagree :
    DifferencesFollow (candidateScore disagreeingTable) (bestDifference disagreeingTable) ∧
    ¬ DifferencesFollow (baselineScore disagreeingTable) (bestDifference disagreeingTable) ∧
    exceptionPairs (baselineScore disagreeingTable) (bestDifference disagreeingTable) =
      {(1, 0), (2, 0)} ∧
    strictlyLowerPairs (candidateScore disagreeingTable) = {(0, 1), (0, 2), (1, 2)} ∧
    strictlyLowerPairs (baselineScore disagreeingTable) = {(1, 0), (1, 2), (2, 0)} ∧
    reversedPairs (baselineScore disagreeingTable) (bestDifference disagreeingTable) =
      {(1, 0), (2, 0)} ∧
    tiedDifferencePairs (baselineScore disagreeingTable) (bestDifference disagreeingTable) = ∅ := by
  decide +kernel

/-- With all differences negative, the magnitude reading follows. -/
theorem disagreeing_magnitudes :
    ∀ σ τ, candidateScore disagreeingTable σ < candidateScore disagreeingTable τ →
      |bestDifference disagreeingTable τ| < |bestDifference disagreeingTable σ| :=
  (differencesFollow_iff_magnitudes _ _ (by decide +kernel)).mp orders_disagree.1

/-- With a positive difference, the signed and magnitude readings differ. -/
def mixedTable : Fin 2 → ℚ × ℚ := fun σ => if σ = 0 then (3 / 10, 1 / 5) else (2 / 5, 3 / 5)

theorem signed_and_magnitude_readings_differ :
    DifferencesFollow (baselineScore mixedTable) (bestDifference mixedTable) ∧
    ¬ ∀ σ τ, baselineScore mixedTable σ < baselineScore mixedTable τ →
      |bestDifference mixedTable τ| < |bestDifference mixedTable σ| := by
  decide +kernel

/-- Tied best errors and tied differences remain explicit. -/
def tiedTable : Fin 3 → ℚ × ℚ := fun σ => if σ = 2 then (3 / 4, 1 / 2) else (1 / 2, 1 / 4)

theorem ties_are_explicit :
    equalScorePairs (baselineScore tiedTable) = {(0, 1), (1, 0)} ∧
    strictlyLowerPairs (baselineScore tiedTable) = {(0, 2), (1, 2)} ∧
    exceptionPairs (baselineScore tiedTable) (bestDifference tiedTable) = {(0, 2), (1, 2)} ∧
    tiedDifferencePairs (baselineScore tiedTable) (bestDifference tiedTable) = {(0, 2), (1, 2)} ∧
    reversedPairs (baselineScore tiedTable) (bestDifference tiedTable) = ∅ ∧
    ¬ DifferencesFollow (baselineScore tiedTable) (bestDifference tiedTable) ∧
    DifferencesWeaklyFollow (baselineScore tiedTable) (bestDifference tiedTable) := by
  decide +kernel

/-- A missing best error removes the complete table and is reported. -/
def partialBests : ScheduleBests (Fin 3) :=
  ⟨fun σ => if σ = 1 then none else some (1 / 2), fun _ => some (1 / 4)⟩

theorem missing_schedule :
    partialBests.missing = {1} ∧ partialBests.table.isNone = true := by
  decide +kernel

def scheduleBaseline (σ : Fin 2) : Experiment evaluation finalDesign (grid 1 2) :=
  if σ = 0 then ExperimentDesign.Examples.baseline
  else ⟨.adam, .l2, fun _ d => ⟨fun _ => predictions (if d = 0 then 3 else 4) 0⟩⟩

def scheduleCandidate (σ : Fin 2) : Experiment evaluation finalDesign (grid 2 3) :=
  if σ = 0 then ExperimentDesign.Examples.candidate
  else ⟨.adamw, .normalizedDecay, fun a d =>
    ⟨fun _ => predictions (if a = 1 ∧ d = 2 then 1 else 3) 0⟩⟩

def experimentBests : ScheduleBests (Fin 2) :=
  scheduleBests (designB := fun _ => finalDesign) (designC := fun _ => finalDesign)
    (gridB := fun _ => grid 1 2) (gridC := fun _ => grid 2 3)
    scheduleBaseline scheduleCandidate .top1

def experimentTable : Fin 2 → ℚ × ℚ := fun σ => if σ = 0 then (1 / 2, 1 / 4) else (3 / 4, 1 / 4)

theorem experiment_bests :
    experimentBests.baseline 0 = some (1 / 2) ∧ experimentBests.baseline 1 = some (3 / 4) ∧
    experimentBests.candidate 0 = some (1 / 4) ∧ experimentBests.candidate 1 = some (1 / 4) := by
  decide +kernel

theorem experiment_table : experimentBests.table = some experimentTable :=
  (ScheduleBests.table_eq_some_iff _ _).mpr (by decide +kernel)

/-- Tied candidate best errors leave no strictly ordered pair, so the
candidate-order statement holds only vacuously; the empty pair set shows it. -/
theorem tied_candidate_order_is_visible :
    strictlyLowerPairs (candidateScore experimentTable) = ∅ ∧
    DifferencesFollow (candidateScore experimentTable) (bestDifference experimentTable) ∧
    exceptionPairs (baselineScore experimentTable) (bestDifference experimentTable) = {(0, 1)} := by
  decide +kernel

end Schedules

/-! ### Sign counts over settings and epochs -/

section SignTables

open MatchedLoss.Examples (baselineDesign)

def signSizes : ObservationIndex 1 2 2 → List ℕ := fun _ => [1]

def baselineLosses (i : ObservationIndex 1 2 2) : ℚ :=
  if i.2.1 = 0 then (if i.2.2 = 0 then 2 else 1) else (if i.2.2 = 0 then 2 else 3 / 2)

def candidateLosses (i : ObservationIndex 1 2 2) : ℚ :=
  if i.2.1 = 0 then (if i.2.2 = 0 then 2 else 1 / 2) else (if i.2.2 = 0 then 5 / 2 else 1)

def baselineErrors (i : ObservationIndex 1 2 2) : ℕ :=
  if i.2.1 = 0 then (if i.2.2 = 0 then 2 else 1) else 2

def candidateErrors (i : ObservationIndex 1 2 2) : ℕ :=
  if i.2.1 = 0 then (if i.2.2 = 0 then 2 else 0) else (if i.2.2 = 0 then 3 else 1)

def signBaseline : LossExperiment evaluation baselineDesign (grid 1 2) signSizes where
  method := .adam
  coefficientConvention := .l2
  observations i := ⟨[⟨1, baselineLosses i⟩], predictions (baselineErrors i) 0⟩
  sizes_preserved _ := rfl
  batches_valid _ := by simp [validBatches]

def signCandidate : LossExperiment evaluation baselineDesign (grid 1 2) signSizes where
  method := .adamw
  coefficientConvention := .normalizedDecay
  observations i := ⟨[⟨1, candidateLosses i⟩], predictions (candidateErrors i) 0⟩
  sizes_preserved _ := rfl
  batches_valid _ := by simp [validBatches]

def settingPairs : Finset ((Fin 1 × Fin 2) × (Fin 1 × Fin 2)) :=
  Finset.univ ×ˢ Finset.univ

theorem sign_tables :
    tableSignCounts settingPairs baselineDesign.plan.eligible
        (lossDifference signBaseline signCandidate) = ⟨3, 3, 2⟩ ∧
    epochSignCounts settingPairs (lossDifference signBaseline signCandidate) 0 = ⟨0, 2, 2⟩ ∧
    epochSignCounts settingPairs (lossDifference signBaseline signCandidate) 1 = ⟨3, 1, 0⟩ ∧
    settingSignCounts baselineDesign.plan.eligible (lossDifference signBaseline signCandidate)
      ((0, 0), (0, 1)) = ⟨0, 1, 1⟩ ∧
    tableSignCounts settingPairs baselineDesign.plan.eligible
        (errorDifference signBaseline signCandidate .top1) = ⟨3, 3, 2⟩ ∧
    epochSignCounts settingPairs (errorDifference signBaseline signCandidate .top1) 1 =
      ⟨3, 1, 0⟩ := by
  decide +kernel

/-- Three frequency readings disagree on the same table: a majority of all
cells, a majority at the last epoch, and some negative epoch for every pair. -/
theorem frequency_readings_differ :
    ¬ ((tableSignCounts settingPairs baselineDesign.plan.eligible
          (lossDifference signBaseline signCandidate)).zero +
        (tableSignCounts settingPairs baselineDesign.plan.eligible
          (lossDifference signBaseline signCandidate)).positive <
        (tableSignCounts settingPairs baselineDesign.plan.eligible
          (lossDifference signBaseline signCandidate)).negative) ∧
    (epochSignCounts settingPairs (lossDifference signBaseline signCandidate) 1).zero +
        (epochSignCounts settingPairs (lossDifference signBaseline signCandidate) 1).positive <
      (epochSignCounts settingPairs (lossDifference signBaseline signCandidate) 1).negative ∧
    ∃ p ∈ settingPairs, (settingSignCounts baselineDesign.plan.eligible
      (lossDifference signBaseline signCandidate) p).negative = 0 := by
  decide +kernel

end SignTables

/-! ### First crossings at every target -/

section Crossings

def earlyValues : Fin 4 → ℚ := fun i =>
  if i = 0 then 1 / 2 else if i = 1 then 1 else if i = 2 then 1 / 4 else 1

def lateValues : Fin 4 → ℚ := fun i => 1 - (i.val : ℚ) / 4

/-- The earlier values reach every target no later, although they are not
pointwise lower; the reversed statement fails. -/
theorem every_target_without_pointwise :
    EarlierAtEveryTarget Finset.univ lateValues earlyValues ∧
    ¬ (∀ i ∈ (Finset.univ : Finset (Fin 4)), earlyValues i ≤ lateValues i) ∧
    ¬ EarlierAtEveryTarget Finset.univ earlyValues lateValues := by
  refine ⟨(earlierAtEveryTarget_iff _ _ _).mpr (by decide +kernel), by decide +kernel, ?_⟩
  rw [earlierAtEveryTarget_iff]
  decide +kernel

theorem crossing_values :
    firstAtMost Finset.univ lateValues (1 / 2) = some 2 ∧
    firstAtMost Finset.univ earlyValues (1 / 2) = some 0 ∧
    firstAtMost Finset.univ lateValues 0 = none := by
  decide +kernel

theorem existing_curves_every_target :
    EarlierAtEveryTarget plan.eligible (ExperimentComparisons.Examples.baseline.rate .top1)
      (ExperimentComparisons.Examples.curve.rate .top1) :=
  earlierAtEveryTarget_of_pointwise _ _ _ ExperimentComparisons.Examples.domination

theorem loss_curves_every_target :
    EarlierAtEveryTarget MatchedLoss.Examples.baselineDesign.plan.eligible
      (lossCurve signBaseline (0, 0)) (lossCurve signCandidate (0, 0)) :=
  (earlierAtEveryTarget_iff _ _ _).mpr (by decide +kernel)

end Crossings

/-! ### Orders between sets of tied optima -/

section SetOrders

theorem set_orders :
    StrongBelow {1 / 1000, 1 / 500} {3 / 1000} ∧
    WeakBelow {1 / 1000, 3 / 1000} {1 / 500, 1 / 250} ∧
    ¬ StrongBelow {1 / 1000, 3 / 1000} {1 / 500, 1 / 250} ∧
    ¬ WeakBelow {3 / 1000} {1 / 1000, 1 / 500} ∧
    ¬ StrongBelow ∅ {1} ∧ ¬ WeakBelow ∅ {1} ∧
    WeakChange {1, 2} {2, 3} ∧ ¬ StrongChange {1, 2} {2, 3} ∧ ¬ WeakChange {2} {2} := by
  decide +kernel

def horizons : Fin 3 → ℚ := fun b => if b = 0 then 25 else if b = 1 then 100 else 400

def optima : Fin 3 → Finset ℚ := fun b =>
  if b = 0 then {3 / 1000} else if b = 1 then {1 / 1000, 1 / 500} else {1 / 1000}

/-- The strong reading fails at the tied pair of longer budgets while the
weak reading holds for every pair. -/
theorem budget_orders :
    longerPairs horizons = {(0, 1), (0, 2), (1, 2)} ∧
    strongDecreasePairs horizons optima = {(0, 1), (0, 2)} ∧
    weakDecreasePairs horizons optima = {(0, 1), (0, 2), (1, 2)} ∧
    ¬ StrongDecrease horizons optima ∧ WeakDecrease horizons optima ∧
    strongChangePairs horizons optima = {(0, 1), (0, 2)} ∧
    weakChangePairs horizons optima = {(0, 1), (0, 2), (1, 2)} := by
  decide +kernel

theorem surface_optima :
    optimalDecays ExperimentComparisons.Examples.surface .top1 = {0, 1 / 1000, 1 / 500} ∧
    optimalRates ExperimentComparisons.Examples.surface .top1 = {1 / 100, 1 / 50} ∧
    experimentOptimalDecays ExperimentDesign.Examples.candidate .top1 = some {1 / 1000, 1 / 500} ∧
    experimentOptimalDecays ExperimentDesign.Examples.noEligible .top1 = none := by
  decide +kernel

end SetOrders

/-! ### Possible and guaranteed first-k sets -/

section TopRanks

theorem top_sets_small :
    topPossible ExperimentComparisons.Examples.surface .top1 2 = {(0, 1), (0, 2), (1, 0)} ∧
    topGuaranteed ExperimentComparisons.Examples.surface .top1 2 = ∅ ∧
    topPossible ExperimentComparisons.Examples.surface .top1 4 =
      {(0, 0), (0, 1), (0, 2), (1, 0), (1, 1)} ∧
    topGuaranteed ExperimentComparisons.Examples.surface .top1 4 = {(0, 1), (0, 2), (1, 0)} ∧
    rankInterval ExperimentComparisons.Examples.surface .top1 (0, 0) = (4, 5) ∧
    rankInterval ExperimentComparisons.Examples.surface .top1 (1, 2) = (6, 6) := by
  decide +kernel

/-- Eight cells at error 1/4 and four at 1/2: twelve possible and eight
guaranteed members of the first ten, so no unique first-ten set exists. -/
def twelveSurface : Surface evaluation (grid 3 4) :=
  ⟨fun a _ => predictions (if a = 2 then 2 else 1) 0⟩

theorem top_ten_boundary :
    (topPossible twelveSurface .top1 printedMarkedCount).card = 12 ∧
    (topGuaranteed twelveSurface .top1 printedMarkedCount).card = 8 ∧
    (2, 0) ∈ topPossible twelveSurface .top1 printedMarkedCount ∧
    (2, 0) ∉ topGuaranteed twelveSurface .top1 printedMarkedCount := by
  decide +kernel

theorem top_ten_boundary_orders :
    (∃ order : EmpiricalConfigurationOrder.Ordering (surfaceScores twelveSurface .top1),
        EmpiricalConfigurationOrder.position order (2, 0) ≤ printedMarkedCount) ∧
      ∃ order : EmpiricalConfigurationOrder.Ordering (surfaceScores twelveSurface .top1),
        printedMarkedCount < EmpiricalConfigurationOrder.position order (2, 0) :=
  (top_boundary_iff twelveSurface .top1 printedMarkedCount (2, 0)).mp
    ⟨top_ten_boundary.2.2.1, top_ten_boundary.2.2.2⟩

end TopRanks

/-! ### The coordinate witness at printed coordinates -/

section PrintedCell

def printedGrid : ParameterGrid 3 3 where
  learningRate a := if a = 0 then 1 / 4 else if a = 1 then 1 / 2 else 1
  decay d := if d = 0 then 1 / 16000 else if d = 1 then 1 / 8000 else 1 / 4000
  learningRate_unique := by decide +kernel
  decay_unique := by decide +kernel

def coupledErrors (a d : Fin 3) : ℕ :=
  if a = 1 ∧ d = 1 then 2 else if a = 1 ∨ d = 1 then 3 else if a = 0 ∧ d = 0 then 1 else 4

def coupledExperiment : Experiment evaluation finalDesign printedGrid :=
  ⟨.sgd, .l2, fun a d => ⟨fun _ => predictions (coupledErrors a d) 0⟩⟩

/-- A single change of the decay improves at the printed cell. -/
def singleChangeExperiment : Experiment evaluation finalDesign printedGrid :=
  ⟨.sgd, .l2, fun a d =>
    ⟨fun _ => predictions (if a = 1 ∧ d = 0 then 1 else coupledErrors a d) 0⟩⟩

theorem printed_cell_checks :
    locateCell printedGrid printedBaseRate printedBaseDecay = some (1, 1) ∧
    printedCellCheck coupledExperiment (by decide) .top1 printedBaseRate printedBaseDecay =
      some true ∧
    printedCellCheck singleChangeExperiment (by decide) .top1 printedBaseRate printedBaseDecay =
      some false ∧
    printedCellCheck coupledExperiment (by decide) .top1 (1 / 3) printedBaseDecay = none := by
  decide +kernel

theorem printed_cell_consequences :
    learningRateMinimizers (coupledExperiment.surface (by decide)) .top1 1 = {1} ∧
    (coupledExperiment.surface (by decide)).sliceMinimizers .top1 1 = {1} ∧
    ((1 : Fin 3), (1 : Fin 3)) ∉ (coupledExperiment.surface (by decide)).gridMinimizers .top1 := by
  obtain ⟨a, b, ha, hb, rates, decays, gridMinimizer⟩ :=
    printedCellCheck_consequences coupledExperiment (by decide) .top1 printedBaseRate
      printedBaseDecay printed_cell_checks.2.1
  have sameRate : a = 1 := printedGrid.learningRate_unique (ha.trans (by decide +kernel))
  have sameDecay : b = 1 := printedGrid.decay_unique (hb.trans (by decide +kernel))
  subst sameRate sameDecay
  exact ⟨rates, decays, gridMinimizer⟩

end PrintedCell

/-! ### The crossing ratio at the error reached at a restart -/

section Restart

def withoutRestarts : Curve evaluation plan := ⟨fun i => predictions (4 - i.val) 0⟩

def withRestarts : Curve evaluation plan :=
  ⟨fun i => predictions (if i = 0 then 3 else if i = 1 then 2 else if i = 2 then 1 else 0) 0⟩

/-- Already attains its restart error before the restart. -/
def earlyRestarts : Curve evaluation plan :=
  ⟨fun i => predictions (if i = 1 then 2 else if i = 3 then 0 else 1) 0⟩

def neverReaches : Curve evaluation plan :=
  ⟨fun i => predictions (if i = 0 ∨ i = 1 then 4 else if i = 2 then 3 else 2) 0⟩

theorem restart_ratio :
    restartCrossing withoutRestarts withRestarts .top1 2 = some ⟨1 / 4, 2, 2, 3, 4⟩ ∧
    (restartCrossing withoutRestarts withRestarts .top1 2).map RestartCrossing.factor = some 2 ∧
    withRestarts.firstCrossing .top1 (withRestarts.rate .top1 2) = some 2 := by
  decide +kernel

/-- The restart checkpoint, not the candidate's own earlier crossing, fixes the
denominator; the two would give 2 and 4 here. -/
theorem restart_differs_from_own_crossing :
    restartCrossing withoutRestarts earlyRestarts .top1 2 = some ⟨1 / 4, 2, 2, 3, 4⟩ ∧
    earlyRestarts.firstCrossing .top1 (earlyRestarts.rate .top1 2) = some 0 ∧
    plan.budget 0 = 1 := by
  decide +kernel

theorem restart_absent_cases :
    restartCrossing neverReaches withRestarts .top1 2 = none ∧
    restartCrossing withoutRestarts withRestarts .top1 3 = none := by
  decide +kernel

def zeroPlan : CheckpointPlan .epochs 4 where
  budget i := if i = 0 then 0 else plan.budget i
  budget_nonneg := by decide +kernel
  budget_monotone := by decide +kernel
  eligible := Finset.univ

def zeroRestarts : Curve evaluation zeroPlan := ⟨withRestarts.predictions⟩

theorem zero_restart_budget :
    restartCrossing withoutRestarts zeroRestarts .top1 0 = none ∧
    withoutRestarts.firstCrossing .top1 (zeroRestarts.rate .top1 0) = some 1 := by
  decide +kernel

end Restart

end AdamW.TerminalReports.Checks
