import AdamW.TerminalReports
import AdamW.EmpiricalRoundedCoordinates
import AdamW.EmpiricalFirstCrossing

/-!
The terminal reports on complete original paired inputs. Every value is the
decoded rounded word retained by the existing importer; the exact count and
batch-weighted references stay attached through the computed signed
discrepancies. A missing, failed or malformed record rejects the import before
any report exists. Supplied records are not authenticated executions.
-/

namespace AdamW.TerminalReports.Original

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalPairedSelection
open EmpiricalPairedComparison (Input)

/-! ### Matched rounded training loss at every tolerance -/

section Tolerance

variable {n classes rB dB kB trainB rC dC kC trainC : ℕ} {expected : EvaluationSet n classes}
  {designB : Design .epochs kB} {gridB : ParameterGrid rB dB}
  {sizesB : ObservationIndex rB dB kB → Fin trainB → ℕ}
  {designC : Design .epochs kC} {gridC : ParameterGrid rC dC}
  {sizesC : ObservationIndex rC dC kC → Fin trainC → ℕ}

/-- The least tolerance at which the rounded query matches a pair: the
absolute difference of its two decoded training-loss words. -/
def roundedThreshold (b : Selected expected designB gridB sizesB)
    (c : Selected expected designC gridC sizesC)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) : ℚ :=
  |(c.pairs pair.2).training.metric.value - (b.pairs pair.1).training.metric.value|

/-- Decoded candidate-minus-baseline test value at the two observations of a pair. -/
def roundedTestDifference (b : Selected expected designB gridB sizesB)
    (c : Selected expected designC gridC sizesC) (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) : ℚ :=
  ((c.pairs pair.2).test.metric metric).value - ((b.pairs pair.1).test.metric metric).value

theorem roundedMatchedPairs_eq_atMost (b : Selected expected designB gridB sizesB)
    (c : Selected expected designC gridC sizesC) (bm cm : ClassificationMetric)
    (tolerance : ℚ) :
    roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance =
      atMost (eligiblePairs (b.side bm) (c.side cm)) (roundedThreshold b c) tolerance := by
  apply Finset.ext
  intro pair
  rw [mem_roundedMatchedPairs_iff, mem_atMost_iff, eligiblePairs, Finset.mem_product]
  constructor
  · rintro ⟨hb, hc, br, cr, readB, readC, close⟩
    simp only [Selected.lossRead, Option.some.injEq] at readB readC
    subst readB readC
    exact ⟨⟨hb, hc⟩, close⟩
  · rintro ⟨⟨hb, hc⟩, close⟩
    exact ⟨hb, hc, _, _, rfl, rfl, close⟩

variable (b : Selected expected designB gridB sizesB) (c : Selected expected designC gridC sizesC)
  (bm cm : ClassificationMetric)

/-- The least rounded threshold over all eligible pairs of selected configurations. -/
def roundedFirstMatching : Option ℚ :=
  minimumValue (eligiblePairs (b.side bm) (c.side cm)) (roundedThreshold b c)

/-- The least rounded threshold of a pair with lower decoded candidate test value. -/
def roundedFirstImproving (metric : ClassificationMetric) : Option ℚ :=
  minimumValue ((eligiblePairs (b.side bm) (c.side cm)).filter fun pair =>
    roundedTestDifference b c metric pair < 0) (roundedThreshold b c)

/-- The least rounded threshold of a pair without lower decoded candidate test value. -/
def roundedFirstNonImproving (metric : ClassificationMetric) : Option ℚ :=
  minimumValue ((eligiblePairs (b.side bm) (c.side cm)).filter fun pair =>
    ¬ roundedTestDifference b c metric pair < 0) (roundedThreshold b c)

theorem rounded_all_improve_iff (metric : ClassificationMetric) (tolerance : ℚ) :
    ((roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance).Nonempty ∧
        ∀ pair ∈ roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance,
          roundedTestDifference b c metric pair < 0) ↔
      (∃ m, roundedFirstMatching b c bm cm = some m ∧ m ≤ tolerance) ∧
        ∀ m, roundedFirstNonImproving b c bm cm metric = some m → tolerance < m := by
  rw [roundedMatchedPairs_eq_atMost]
  exact atMost_all_iff _ _ (fun pair => roundedTestDifference b c metric pair < 0) _

theorem rounded_some_improves_iff (metric : ClassificationMetric) (tolerance : ℚ) :
    (∃ pair ∈ roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance,
        roundedTestDifference b c metric pair < 0) ↔
      ∃ m, roundedFirstImproving b c bm cm metric = some m ∧ m ≤ tolerance := by
  rw [roundedMatchedPairs_eq_atMost]
  exact atMost_exists_iff _ _ (fun pair => roundedTestDifference b c metric pair < 0) _

theorem rounded_matched_eq_iff {tolerance tolerance' : ℚ} (h : tolerance ≤ tolerance') :
    roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance =
        roundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance' ↔
      ∀ pair ∈ eligiblePairs (b.side bm) (c.side cm),
        ¬ (tolerance < roundedThreshold b c pair ∧ roundedThreshold b c pair ≤ tolerance') := by
  rw [roundedMatchedPairs_eq_atMost, roundedMatchedPairs_eq_atMost]
  exact atMost_eq_iff _ _ h

end Tolerance

section ToleranceInputs

variable {n classes rB dB kB trainB testB rC dC kC trainC testC : ℕ}
  {expected : EvaluationSet n classes}

/-- The public loss-matching query returns, at every nonnegative tolerance,
the eligible pairs whose rounded threshold does not exceed it. -/
theorem compareInputs_eq_atMost (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC) (bm cm : ClassificationMetric)
    (tolerance : ℚ) (nonnegative : 0 ≤ tolerance)
    (b : Selected expected baseline.design baseline.grid baseline.sizes)
    (c : Selected expected candidate.design candidate.grid candidate.sizes)
    (hb : baseline.select = some b) (hc : candidate.select = some c) :
    EmpiricalPairedComparison.compareInputs baseline candidate bm cm tolerance =
      some (atMost (eligiblePairs (b.side bm) (c.side cm)) (roundedThreshold b c) tolerance) := by
  have rb := baseline.readings b hb bm
  have rc := candidate.readings c hc cm
  unfold EmpiricalPairedComparison.compareInputs
  rw [ite_eq_left nonnegative]
  simp only [hb, hc]
  change checkedRoundedMatchedPairs (b.side bm) (c.side cm) b.lossRead c.lossRead tolerance = _
  rw [checkedRoundedMatchedPairs_of_readings _ _ _ _ rb rc, roundedMatchedPairs_eq_atMost]

/-- Exact batch-weighted loss and signed discrepancy of every training reading. -/
theorem training_reading {r d k trainBatches testBatches : ℕ}
    (input : Input expected r d k trainBatches testBatches)
    (selected : Selected expected input.design input.grid input.sizes)
    (accepted : input.select = some selected) (i : ObservationIndex r d k) :
    (selected.pairs i).training.metric.exact = selected.experiment.loss i ∧
      (selected.pairs i).training.metric.discrepancy =
        (selected.pairs i).training.metric.value - (selected.pairs i).training.metric.exact := by
  obtain ⟨result, read, exactLoss, discrepancy, -⟩ := input.original_loss selected accepted i
  simp only [Selected.lossRead, Option.some.injEq] at read
  subst read
  exact ⟨exactLoss, discrepancy⟩

private theorem abs_le_add_of_eq_add (x y e : ℚ) (h : x = y + e) : |x| ≤ |y| + |e| := by
  rw [h]
  exact abs_add_le y e

/-- The rounded threshold exceeds the exact threshold by at most the computed
difference of the two signed discrepancies; no bound on them is assumed. -/
theorem roundedThreshold_le_exact (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (b : Selected expected baseline.design baseline.grid baseline.sizes)
    (c : Selected expected candidate.design candidate.grid candidate.sizes)
    (hb : baseline.select = some b) (hc : candidate.select = some c)
    (bm cm : ClassificationMetric) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    roundedThreshold b c pair ≤ matchingThreshold (b.side bm) (c.side cm) pair +
      |(c.pairs pair.2).training.metric.discrepancy -
        (b.pairs pair.1).training.metric.discrepancy| := by
  obtain ⟨be, bd⟩ := training_reading baseline b hb pair.1
  obtain ⟨ce, cd⟩ := training_reading candidate c hc pair.2
  show |_ - _| ≤ |c.experiment.loss pair.2 - b.experiment.loss pair.1| + _
  apply abs_le_add_of_eq_add
  rw [cd, bd, ce, be]
  ring

/-- The exact threshold exceeds the rounded threshold by at most the same
computed discrepancy difference. -/
theorem exact_le_roundedThreshold (baseline : Input expected rB dB kB trainB testB)
    (candidate : Input expected rC dC kC trainC testC)
    (b : Selected expected baseline.design baseline.grid baseline.sizes)
    (c : Selected expected candidate.design candidate.grid candidate.sizes)
    (hb : baseline.select = some b) (hc : candidate.select = some c)
    (bm cm : ClassificationMetric) (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    matchingThreshold (b.side bm) (c.side cm) pair ≤ roundedThreshold b c pair +
      |(c.pairs pair.2).training.metric.discrepancy -
        (b.pairs pair.1).training.metric.discrepancy| := by
  obtain ⟨be, bd⟩ := training_reading baseline b hb pair.1
  obtain ⟨ce, cd⟩ := training_reading candidate c hc pair.2
  rw [abs_sub_comm ((c.pairs pair.2).training.metric.discrepancy)]
  show |c.experiment.loss pair.2 - b.experiment.loss pair.1| ≤ |_ - _| + _
  apply abs_le_add_of_eq_add
  rw [cd, bd, ce, be]
  ring

end ToleranceInputs

/-! ### Best rounded values per schedule -/

section Bests

variable {n classes : ℕ} {expected : EvaluationSet n classes}

/-- The least decoded selected value over all declared cells of an accepted
input; `none` when the import fails or no cell is declared. -/
def roundedBest {r d k trainBatches testBatches : ℕ}
    (input : Input expected r d k trainBatches testBatches) (metric : ClassificationMetric) :
    Option ℚ :=
  input.select.bind fun selected =>
    minimumValue Finset.univ fun cell => (selected.report metric cell).value

theorem roundedBest_eq_some_iff {r d k trainBatches testBatches : ℕ}
    (input : Input expected r d k trainBatches testBatches) (metric : ClassificationMetric)
    (v : ℚ) :
    roundedBest input metric = some v ↔
      ∃ selected, input.select = some selected ∧
        ∃ cell ∈ selected.configurations metric, (selected.report metric cell).value = v := by
  unfold roundedBest
  rw [Option.bind_eq_some_iff]
  constructor
  · rintro ⟨selected, hs, hv⟩
    obtain ⟨cell, minimal, same⟩ := (minimumValue_eq_some_iff _ _ _).mp hv
    exact ⟨selected, hs, cell, (selected.configurations_iff metric cell).mpr minimal, same⟩
  · rintro ⟨selected, hs, cell, member, same⟩
    exact ⟨selected, hs, (minimumValue_eq_some_iff _ _ _).mpr
      ⟨cell, (selected.configurations_iff metric cell).mp member, same⟩⟩

theorem roundedBest_rejects_missing {r d k trainBatches testBatches : ℕ}
    (input : Input expected r d k trainBatches testBatches) (metric : ClassificationMetric)
    (i : ObservationIndex r d k) (missing : (input.entries i).payload = none) :
    roundedBest input metric = none := by
  unfold roundedBest
  simp [input.rejects_missing i missing]

/-- Best decoded values of baseline and candidate inputs for every declared
schedule; grids and designs may differ between schedules. -/
def roundedScheduleBests {ι : Type*} {rB dB kB trB teB rC dC kC trC teC : ι → ℕ}
    (baseline : (σ : ι) → Input expected (rB σ) (dB σ) (kB σ) (trB σ) (teB σ))
    (candidate : (σ : ι) → Input expected (rC σ) (dC σ) (kC σ) (trC σ) (teC σ))
    (metric : ClassificationMetric) : ScheduleBests ι :=
  ⟨fun σ => roundedBest (baseline σ) metric, fun σ => roundedBest (candidate σ) metric⟩

end Bests

/-! ### Rounded differences over settings and epochs -/

section Curves

variable {n classes k rB dB trainB rC dC trainC : ℕ} {expected : EvaluationSet n classes}
  {designB designC : Design .epochs k} {gridB : ParameterGrid rB dB}
  {gridC : ParameterGrid rC dC}
  {sizesB : ObservationIndex rB dB k → Fin trainB → ℕ}
  {sizesC : ObservationIndex rC dC k → Fin trainC → ℕ}

/-- Decoded candidate-minus-baseline training loss at the same checkpoint index. -/
def roundedLossDifference (b : Selected expected designB gridB sizesB)
    (c : Selected expected designC gridC sizesC)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) : ℚ :=
  (c.pairs (settings.2.1, settings.2.2, i)).training.metric.value -
    (b.pairs (settings.1.1, settings.1.2, i)).training.metric.value

/-- Decoded candidate-minus-baseline test value at the same checkpoint index. -/
def roundedErrorDifference (b : Selected expected designB gridB sizesB)
    (c : Selected expected designC gridC sizesC) (metric : ClassificationMetric)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) : ℚ :=
  ((c.pairs (settings.2.1, settings.2.2, i)).test.metric metric).value -
    ((b.pairs (settings.1.1, settings.1.2, i)).test.metric metric).value

end Curves

section CurveInputs

variable {n classes k rB dB trainB testB rC dC trainC testC : ℕ}
  {expected : EvaluationSet n classes}

/-- On accepted inputs that start at the same epoch, each checkpoint index has
the same budget, that is the same epoch, on both sides. -/
theorem same_index_same_epoch (baseline : Input expected rB dB k trainB testB)
    (candidate : Input expected rC dC k trainC testC)
    (b : Selected expected baseline.design baseline.grid baseline.sizes)
    (c : Selected expected candidate.design candidate.grid candidate.sizes)
    (hb : baseline.select = some b) (hc : candidate.select = some c)
    (start : baseline.startEpoch = candidate.startEpoch) (i : Fin k) :
    baseline.design.plan.budget i = candidate.design.plan.budget i := by
  have eb := (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _
    (importSelected_sound _ _ _ _ _ _ _ _ _ hb).1).1 i
  have ec := (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _
    (importSelected_sound _ _ _ _ _ _ _ _ _ hc).1).1 i
  rw [eb, ec, start]

end CurveInputs

/-! ### Rounded optimal decay coordinates -/

section Optima

variable {n classes r d k trainBatches : ℕ} {expected : EvaluationSet n classes}
  {design : Design .epochs k} {grid : ParameterGrid r d}
  {sizes : ObservationIndex r d k → Fin trainBatches → ℕ}

/-- Decay coordinates of every tied rounded-selected configuration. -/
def roundedOptimalDecays (selected : Selected expected design grid sizes)
    (metric : ClassificationMetric) : Finset ℚ :=
  (selected.configurations metric).image fun cell => grid.decay cell.2

theorem mem_roundedOptimalDecays_iff (selected : Selected expected design grid sizes)
    (metric : ClassificationMetric) (x : ℚ) :
    x ∈ roundedOptimalDecays selected metric ↔
      ∃ cell, IsMinimizer Finset.univ (fun c => (selected.report metric c).value) cell ∧
        grid.decay cell.2 = x := by
  rw [roundedOptimalDecays, Finset.mem_image]
  constructor
  · rintro ⟨cell, member, same⟩
    exact ⟨cell, (selected.configurations_iff metric cell).mp member, same⟩
  · rintro ⟨cell, minimal, same⟩
    exact ⟨cell, (selected.configurations_iff metric cell).mpr minimal, same⟩

end Optima

/-! ### The coordinate witness at printed coordinates on original inputs -/

section PrintedCell

variable {n classes r d k trainBatches testBatches : ℕ} {expected : EvaluationSet n classes}

/-- The existing original-input coordinate check with both complete declared
axes at the cell carrying the printed coordinates. `none` when a printed
coordinate is not declared or the complete import fails. -/
def printedInputCheck (input : Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (rate decay : ℚ) : Option Bool :=
  (locateCell input.grid rate decay).bind fun cell =>
    EmpiricalRoundedCoordinates.checkInput input metric Finset.univ Finset.univ cell.1 cell.2

theorem printedInputCheck_true_iff (input : Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (rate decay : ℚ) :
    printedInputCheck input metric rate decay = some true ↔
      ∃ cell, locateCell input.grid rate decay = some cell ∧
        EmpiricalRoundedCoordinates.checkInput input metric Finset.univ Finset.univ
          cell.1 cell.2 = some true := by
  unfold printedInputCheck
  exact Option.bind_eq_some_iff

theorem printedInputCheck_eq_none_iff (input : Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (rate decay : ℚ) :
    printedInputCheck input metric rate decay = none ↔
      locateCell input.grid rate decay = none ∨ input.select = none := by
  unfold printedInputCheck EmpiricalRoundedCoordinates.checkInput
    EmpiricalRoundedCoordinates.importQuery EmpiricalRoundedSlices.importSlices
  cases located : locateCell input.grid rate decay with
  | none => simp
  | some cell => simp

/-- A positive answer yields the complete original selection and its rounded
full-axis consequences at the printed cell. -/
theorem printedInputCheck_consequences (input : Input expected r d k trainBatches testBatches)
    (metric : ClassificationMetric) (rate decay : ℚ)
    (positive : printedInputCheck input metric rate decay = some true) :
    ∃ a b, input.grid.learningRate a = rate ∧ input.grid.decay b = decay ∧
      ∃ q : EmpiricalRoundedCoordinates.Query input metric,
        EmpiricalRoundedCoordinates.importQuery input metric Finset.univ Finset.univ a b =
          some q ∧
        input.select = some q.slices.selected ∧
        (∀ i, (input.entries i).status = .complete) ∧
        q.slices.bestRates b = {a} ∧ q.slices.bestDecays a = {b} ∧
        (a, b) ∉ q.slices.selected.configurations metric := by
  obtain ⟨cell, located, checked⟩ := (printedInputCheck_true_iff _ _ _ _).mp positive
  obtain ⟨ha, hb⟩ := (locateCell_eq_some_iff _ _ _ _).mp located
  exact ⟨cell.1, cell.2, ha, hb,
    EmpiricalRoundedCoordinates.checkInput_full_axis_consequences input metric cell.1 cell.2
      checked⟩

end PrintedCell

/-! ### The crossing ratio at a restart on original inputs -/

section FirstCrossing

variable {n classes r d k trainBatches : ℕ} {expected : EvaluationSet n classes}
  {design : Design .epochs k} {grid : ParameterGrid r d}
  {sizes : ObservationIndex r d k → Fin trainBatches → ℕ}

/-- The existing original-input first crossing is the shared query `firstAtMost`
on decoded values. -/
theorem first_eq_firstAtMost (selected : Selected expected design grid sizes)
    (cell : Fin r × Fin d) (metric : ClassificationMetric) (target : ℚ) :
    EmpiricalFirstCrossing.first selected cell metric target =
      firstAtMost design.plan.eligible
        (fun i => (EmpiricalFirstCrossing.measurement selected cell metric i).value) target :=
  rfl

end FirstCrossing

section Restart

variable {n classes kW kR rW dW rR dR trainW trainR : ℕ} {expected : EvaluationSet n classes}
  {designW : Design .epochs kW} {designR : Design .epochs kR}
  {gridW : ParameterGrid rW dW} {gridR : ParameterGrid rR dR}
  {sizesW : ObservationIndex rW dW kW → Fin trainW → ℕ}
  {sizesR : ObservationIndex rR dR kR → Fin trainR → ℕ}

/-- The candidate's decoded test value at the declared restart checkpoint is
the target; the baseline's first eligible crossing and both epoch budgets are
reported, for one pair of configurations. -/
def roundedRestartCrossing (baseline : Selected expected designW gridW sizesW)
    (candidate : Selected expected designR gridR sizesR) (metric : ClassificationMetric)
    (baselineCell : Fin rW × Fin dW) (candidateCell : Fin rR × Fin dR) (restart : Fin kR) :
    Option (RestartCrossing kW kR) :=
  if 0 < designR.plan.budget restart then
    (EmpiricalFirstCrossing.first baseline baselineCell metric
        (EmpiricalFirstCrossing.measurement candidate candidateCell metric restart).value).map
      fun j =>
        ⟨(EmpiricalFirstCrossing.measurement candidate candidateCell metric restart).value,
          restart, designR.plan.budget restart, j, designW.plan.budget j⟩
  else none

theorem roundedRestartCrossing_eq_some_iff (baseline : Selected expected designW gridW sizesW)
    (candidate : Selected expected designR gridR sizesR) (metric : ClassificationMetric)
    (baselineCell : Fin rW × Fin dW) (candidateCell : Fin rR × Fin dR) (restart : Fin kR)
    (q : RestartCrossing kW kR) :
    roundedRestartCrossing baseline candidate metric baselineCell candidateCell restart =
        some q ↔
      0 < designR.plan.budget restart ∧
        ∃ j, EmpiricalFirstCrossing.first baseline baselineCell metric
            (EmpiricalFirstCrossing.measurement candidate candidateCell metric restart).value =
              some j ∧
          q = ⟨(EmpiricalFirstCrossing.measurement candidate candidateCell metric restart).value,
            restart, designR.plan.budget restart, j, designW.plan.budget j⟩ := by
  unfold roundedRestartCrossing
  by_cases positive : 0 < designR.plan.budget restart
  · rw [ite_eq_left positive, Option.map_eq_some_iff]
    constructor
    · rintro ⟨j, found, rfl⟩
      exact ⟨positive, j, found, rfl⟩
    · rintro ⟨-, j, found, rfl⟩
      exact ⟨j, found, rfl⟩
  · rw [ite_eq_right positive]
    constructor
    · intro absurdity
      cases absurdity
    · rintro ⟨absurdity, -⟩
      exact absurd absurdity positive

theorem roundedRestartCrossing_factor_iff (baseline : Selected expected designW gridW sizesW)
    (candidate : Selected expected designR gridR sizesR) (metric : ClassificationMetric)
    (baselineCell : Fin rW × Fin dW) (candidateCell : Fin rR × Fin dR) (restart : Fin kR)
    {q : RestartCrossing kW kR}
    (found : roundedRestartCrossing baseline candidate metric baselineCell candidateCell restart =
      some q) (factor : ℚ) :
    factor ≤ q.factor ↔ factor * q.restartBudget ≤ q.crossingBudget := by
  obtain ⟨positive, j, -, rfl⟩ := (roundedRestartCrossing_eq_some_iff _ _ _ _ _ _ _).mp found
  exact le_div_iff₀ positive

end Restart

section RestartInputs

variable {n classes kW kR rW dW rR dR trainW testW trainR testR : ℕ}
  {expected : EvaluationSet n classes}

/-- On accepted inputs both reported budgets are original epoch numbers, and
the crossing is the earliest eligible attainment of the decoded target. -/
theorem roundedRestartCrossing_epochs (baselineInput : Input expected rW dW kW trainW testW)
    (candidateInput : Input expected rR dR kR trainR testR)
    (baseline : Selected expected baselineInput.design baselineInput.grid baselineInput.sizes)
    (candidate : Selected expected candidateInput.design candidateInput.grid candidateInput.sizes)
    (hW : baselineInput.select = some baseline) (hR : candidateInput.select = some candidate)
    (metric : ClassificationMetric) (baselineCell : Fin rW × Fin dW)
    (candidateCell : Fin rR × Fin dR) (restart : Fin kR) {q : RestartCrossing kW kR}
    (found : roundedRestartCrossing baseline candidate metric baselineCell candidateCell restart =
      some q) :
    q.restartBudget = ((candidateInput.startEpoch + restart.val : ℕ) : ℚ) ∧
      q.crossingBudget = ((baselineInput.startEpoch + q.crossing.val : ℕ) : ℚ) ∧
      q.crossing ∈ baselineInput.design.plan.eligible ∧
      (EmpiricalFirstCrossing.measurement baseline baselineCell metric q.crossing).value ≤
        q.target ∧
      ∀ j ∈ baselineInput.design.plan.eligible,
        (EmpiricalFirstCrossing.measurement baseline baselineCell metric j).value ≤ q.target →
          q.crossing ≤ j := by
  obtain ⟨-, j, hj, rfl⟩ := (roundedRestartCrossing_eq_some_iff _ _ _ _ _ _ _).mp found
  have eW := (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _
    (importSelected_sound _ _ _ _ _ _ _ _ _ hW).1).1
  have eR := (EmpiricalLossExperiment.importExperiment_entries _ _ _ _ _ _ _ _ _
    (importSelected_sound _ _ _ _ _ _ _ _ _ hR).1).1
  have hit := (EmpiricalFirstCrossing.first_eq_some_iff _ _ _ _ _).mp hj
  exact ⟨eR restart, eW j, hit.1, hit.2.1, hit.2.2⟩

end RestartInputs

end AdamW.TerminalReports.Original
