import AdamW.ReportedPairedMeaning

/-!
Synthetic discriminating examples. None is a historical centre, checkpoint,
setting, run or observation from either paper panel.
-/

namespace AdamW.ReportedPairedMeaningChecks

open AdamW AdamW.Execution AdamW.ReportedPairedMeaning

private structure Record where
  setting : Setting ℕ
  loss : ℚ
  error : ℚ

private def measurement : Measurement Record ℚ :=
  ⟨Record.loss, Record.error, .top1, .percent⟩

private def metadata : ReportedPaired.QuantityMetadata :=
  ⟨some "synthetic loss", none, none, .top1, .percent, none, none⟩

private def point (x : ℚ) : Reading := .figure x x (le_refl x) "synthetic only"

private def row (loss error : ℚ) : ReportedPaired.PairReading :=
  ⟨point loss, point error, none⟩

private def baseline : ReportedPaired.Series :=
  ⟨metadata, [row 1 3, row 3 5]⟩

private def candidate : ReportedPaired.Series :=
  ⟨metadata, [row 1 2, row 4 4]⟩

private def baselineMeaning : DeclaredSelection measurement Record.setting baseline where
  setting := (.adam, 0)
  item := fun i => ⟨(.adam, 0), if i.val = 0 then 1 else 3,
    if i.val = 0 then 3 else 5⟩
  atSetting := by intro i; rfl
  metric := rfl
  unit := rfl
  admitted := by
    intro i
    fin_cases i <;>
      norm_num [baseline, row, point, ReportedPaired.Series.reading,
        Reading.Admits, Reading.lower, Reading.upper, measurement]

private def candidateMeaning : DeclaredSelection measurement Record.setting candidate where
  setting := (.adamw, 0)
  item := fun i => ⟨(.adamw, 0), if i.val = 0 then 1 else 4,
    if i.val = 0 then 2 else 4⟩
  atSetting := by intro i; rfl
  metric := rfl
  unit := rfl
  admitted := by
    intro i
    fin_cases i <;>
      norm_num [candidate, row, point, ReportedPaired.Series.reading,
        Reading.Admits, Reading.lower, Reading.upper, measurement]

private def pairedQuery := query baselineMeaning candidateMeaning

/-- The entire two-by-two set changes with additive tolerance. No original
reading is replaced by a favorable pair, region or newly chosen threshold. -/
theorem full_tolerance_profile :
    (pairedQuery.robust 0).card = 1 ∧
    (pairedQuery.robust 1).card = 2 ∧
    (pairedQuery.robust 2).card = 3 ∧
    (pairedQuery.robust 3).card = 4 ∧
    pairedQuery.possible (-1) = ∅ := by
  decide +kernel

theorem measured_query_for_every_tolerance (tolerance : ℚ)
    (p : ReportedPaired.PairIndex baseline candidate) :
    p ∈ pairedQuery.actual baselineMeaning.exact candidateMeaning.exact tolerance ↔
      |(candidateMeaning.item p.2).loss - (baselineMeaning.item p.1).loss| ≤ tolerance :=
  actual_iff baselineMeaning candidateMeaning tolerance p

theorem zero_tolerance_means_equal_measured_losses
    (p : ReportedPaired.PairIndex baseline candidate) :
    p ∈ pairedQuery.actual baselineMeaning.exact candidateMeaning.exact 0 ↔
      (candidateMeaning.item p.2).loss = (baselineMeaning.item p.1).loss := by
  rw [measured_query_for_every_tolerance]
  simp [abs_nonpos_iff, sub_eq_zero]

theorem signed_measured_comparison :
    (candidateMeaning.item ⟨0, by decide⟩).error -
      (baselineMeaning.item ⟨0, by decide⟩).error ≤ -(1 : ℚ) := by
  have result := robust_measurement_comparison baselineMeaning candidateMeaning 0
    (⟨0, by decide⟩, ⟨0, by decide⟩) (by
      apply (ReportedPaired.mem_robustlyMatched_iff baseline candidate 0 _).mpr
      norm_num [ReportedPaired.pairMaxLoss, ReportedPaired.maxAbsDifference,
        baseline, candidate, ReportedPaired.Series.reading, row, point,
        Reading.upper, Reading.lower])
  have bound := result.2.2
  norm_num [ReportedPaired.pairErrorUpper, ReportedPaired.errorDifferenceUpper,
    baseline, candidate, ReportedPaired.Series.reading, row, point,
    Reading.upper, Reading.lower, measurement] at bound ⊢ <;> linarith only [bound]

/-- Identical labels do not make two different loss functions equal. -/
theorem same_labels_different_measurements :
    let changed : Measurement Record ℚ :=
      { measurement with loss := fun r => r.loss + 1 }
    changed.errorMetric = measurement.errorMetric ∧
    changed.errorUnit = measurement.errorUnit ∧
    changed.loss ⟨(.adam, 0), 1, 3⟩ ≠ measurement.loss ⟨(.adam, 0), 1, 3⟩ := by
  norm_num [measurement]

private def threeRecords : WeightedSample ℚ where
  entries := [(1, 0), (1, 0), (1, 1)]
  nonempty := by simp
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> norm_num

private def unequalWeights : WeightedSample ℚ where
  entries := [(2, 0), (1, 1)]
  nonempty := by simp
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num

theorem repeated_records_and_weights_retained :
    threeRecords.mean id = (1 / 3 : ℚ) ∧
    unequalWeights.mean id = (1 / 3 : ℚ) ∧
    unequalWeights.mean id ≠ (1 / 2 : ℚ) := by
  norm_num [threeRecords, unequalWeights, WeightedSample.mean,
    WeightedSample.batches, MatchedLoss.weightedTotal, MatchedLoss.totalExamples]

private def settingRecords : SettingSample Record.setting where
  setting := (.adam, 0)
  sample := {
    entries := [(1, ⟨(.adam, 0), 1, 3⟩), (3, ⟨(.adam, 0), 3, 5⟩)]
    nonempty := by simp
    positive := by
      intro e he
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> norm_num }
  atSetting := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> rfl

theorem setting_aggregate_coordinates_computed :
    (settingSampleMeasurement measurement Record.setting).loss settingRecords = (5 / 2 : ℚ) ∧
    (settingSampleMeasurement measurement Record.setting).error settingRecords = (9 / 2 : ℚ) := by
  norm_num [settingSampleMeasurement, settingRecords, measurement, WeightedSample.mean,
    WeightedSample.batches, MatchedLoss.weightedTotal, MatchedLoss.totalExamples]

theorem one_setting_cannot_contain_both_methods (input : SettingSample Record.setting)
    (adam : (1, ⟨(.adam, 0), 1, 3⟩) ∈ input.sample.entries)
    (adamw : (1, ⟨(.adamw, 0), 1, 2⟩) ∈ input.sample.entries) : False := by
  have same := (input.atSetting _ adam).trans (input.atSetting _ adamw).symm
  have methods := congrArg Prod.fst same
  cases methods

private def twoValues (x y : ℚ) : WeightedSample ℚ where
  entries := [(1, x), (1, y)]
  nonempty := by simp
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num

private def choices : Finset (Setting ℕ) := {(.adam, 0), (.adam, 1), (.adam, 2)}

private def candidateSamples (setting : Setting ℕ) : WeightedSample ℚ :=
  if setting.2 = 0 then twoValues 0 6 else twoValues 2 2

/-- Every supplied tied minimum is returned. The setting declared in the
synthetic baseline is not thereby a minimum of this supplied candidate list. -/
theorem recomputed_selection_retains_ties :
    selectedSettings choices candidateSamples (fun sample => sample.mean id) =
      {(.adam, 1), (.adam, 2)} ∧
    baselineMeaning.setting ∉
      selectedSettings choices candidateSamples (fun sample => sample.mean id) := by
  decide +kernel

theorem empty_candidates_do_not_select :
    selectedSettings (∅ : Finset (Setting ℕ)) candidateSamples
      (fun sample => sample.mean id) = ∅ := by
  simp [selectedSettings]

/-- Selection by a different specified quantity can select a different
setting, even when the reporting data are unchanged. -/
theorem changing_selection_measure_changes_setting :
    selectedSettings choices (fun s => s.2)
      (fun n => (n : ℚ)) = {(.adam, 0)} ∧
    selectedSettings choices (fun s => s.2)
      (fun n => -(n : ℚ)) = {(.adam, 2)} := by
  decide +kernel

private def states : WeightedSample (Bool × Unit) where
  entries := [(1, (false, ())), (1, (true, ()))]
  nonempty := by simp
  positive := by
    intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> norm_num

/-- Same example-loss function, examples and weights; only the parameter
state used for evaluation changes. Equality of these losses is not automatic. -/
theorem trajectory_is_not_final_model_risk :
    trajectoryLoss (fun s _ => if s then 2 else 0) states = (1 : ℚ) ∧
    finalModelRisk (fun s _ => if s then 2 else 0) true states = (2 : ℚ) := by
  norm_num [trajectoryLoss, finalModelRisk, states, WeightedSample.mean,
    WeightedSample.batches, MatchedLoss.weightedTotal, MatchedLoss.totalExamples]

theorem reinterpretation_can_consume_both_discrepancies :
    |(1 : ℚ) - 1| ≤ 0 ∧ |(0 : ℚ) - 1| ≤ 1 ∧
    |(2 : ℚ) - 1| ≤ 1 ∧ |(2 : ℚ) - 0| = 1 + 0 + 1 ∧
    ¬ |(2 : ℚ) - 0| ≤ 0 := by
  norm_num

/-- The non-entailment theorem is witnessed by actual computed means, not a
free "aggregate is correct" predicate. The selected losses may all equal one. -/
theorem mean_order_can_reverse_after_selection :
    (twoValues 1 3).mean id < (twoValues 0 6).mean id ∧
    ExperimentComparisons.minimumValue Finset.univ
      (fun i : Fin 2 => if i = 0 then (1 : ℚ) else 3) = some 1 ∧
    ExperimentComparisons.minimumValue Finset.univ
      (fun i : Fin 2 => if i = 0 then (0 : ℚ) else 6) = some 0 ∧
    (1 : ℚ) > 0 ∧
    (∀ i j : Fin 2, (fun _ : Fin 2 => (1 : ℚ)) i = (fun _ : Fin 2 => (1 : ℚ)) j) := by
  decide +kernel

private def source : PaperLocation :=
  ⟨"synthetic", "no historical file", "", "two segments"⟩

private noncomputable def region : ReportedPairedDisplayed.Region :=
  ⟨1, 2, by norm_num⟩

private noncomputable def displayed (left right value : ℝ)
    (positive : left < right) (leftBound : left ≤ 1) (rightBound : 2 ≤ right)
    (reading : Reading) (admitted : ReportedPairedDisplayed.Admitted reading value) :
    ReportedPairedDisplayed.Series source region reading where
  last := 1
  centre := fun i => ⟨if i = 0 then left else right, value⟩
  increasing := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa using positive
  readings := by intro i hi; exact admitted
  leftIndex := fun _ => 0
  indexValid := by intro u inside; norm_num
  bracket := by
    intro u inside
    change 1 ≤ u ∧ u ≤ 2 at inside
    change left ≤ u ∧ u ≤ right
    exact ⟨leftBound.trans inside.1, inside.2.trans rightBound⟩

private noncomputable def displayedBaseline := displayed 0 2 3
  (by norm_num) (by norm_num) (by norm_num) (point 3)
  (by norm_num [ReportedPairedDisplayed.Admitted, point, Reading.lower, Reading.upper])

private noncomputable def displayedCandidate := displayed 1 3 2
  (by norm_num) (by norm_num) (by norm_num) (point 2)
  (by norm_num [ReportedPairedDisplayed.Admitted, point, Reading.lower, Reading.upper])

private noncomputable def displayedBaselineMeaning :
    DisplayedMeaning measurement.toReal Record.setting displayedBaseline (fun x => x + 1) where
  setting := (.adam, 0)
  item := fun i => ⟨(.adam, 0), if i = 0 then 1 else 3, 3⟩
  atSetting := by intro i hi; rfl
  percent := rfl
  increasing := by intro x y h; dsimp; linarith
  lossMeaning := by
    intro i hi
    by_cases h : i = 0 <;>
      norm_num [Measurement.toReal, measurement, displayedBaseline, displayed, h]
  errorMeaning := by intro i hi; norm_num [Measurement.toReal, measurement, displayedBaseline, displayed]

private noncomputable def displayedCandidateMeaning :
    DisplayedMeaning measurement.toReal Record.setting displayedCandidate (fun x => x + 1) where
  setting := (.adamw, 0)
  item := fun i => ⟨(.adamw, 0), if i = 0 then 2 else 4, 2⟩
  atSetting := by intro i hi; rfl
  percent := rfl
  increasing := by intro x y h; dsimp; linarith
  lossMeaning := by
    intro i hi
    by_cases h : i = 0 <;>
      norm_num [Measurement.toReal, measurement, displayedCandidate, displayed, h]
  errorMeaning := by intro i hi; norm_num [Measurement.toReal, measurement, displayedCandidate, displayed]

/-- The counterexample also inhabits the existing whole-region interface.
Both functions are evaluated at one common interior coordinate, but none of
their finite measured endpoints has the same loss as an endpoint on the other. -/
theorem displayed_comparison_without_equal_checkpoint_pair :
    region.Contains (3 / 2) ∧
    (displayedCandidate.calibratedPoint (fun x => x + 1) (3 / 2)).1 =
      (displayedBaseline.calibratedPoint (fun x => x + 1) (3 / 2)).1 ∧
    displayedCandidate.error (3 / 2) - displayedBaseline.error (3 / 2) ≤ -(1 : ℝ) ∧
    ¬ ∃ i ≤ displayedBaseline.last, ∃ j ≤ displayedCandidate.last,
      (displayedCandidate.centre j).horizontal + 1 =
        (displayedBaseline.centre i).horizontal + 1 := by
  refine ⟨by norm_num [region, ReportedPairedDisplayed.Region.Contains], rfl, ?_, ?_⟩
  · norm_num [ReportedPairedDisplayed.Series.error, ReportedPairedDisplayed.interpolate,
      displayedCandidate, displayedBaseline, displayed]
  · rintro ⟨i, hi, j, hj, same⟩
    change i ≤ 1 at hi
    change j ≤ 1 at hj
    have casesI : i = 0 ∨ i = 1 := by omega
    have casesJ : j = 0 ∨ j = 1 := by omega
    rcases casesI with rfl | rfl <;> rcases casesJ with rfl | rfl <;>
      norm_num [displayedCandidate, displayedBaseline, displayed] at same

theorem positive_interpretation_premises {Record Configuration : Type*}
    {m : Measurement Record ℝ} {settingOf : Record → Setting Configuration}
    (b : DisplayedMeaning m settingOf displayedBaseline (fun x => x + 1))
    (c : DisplayedMeaning m settingOf displayedCandidate (fun x => x + 1)) :
    |m.loss (c.item 0) - m.loss (b.item 0)| ≤ 1 ∧
    m.error (c.item 0) - m.error (b.item 0) ≤ -(1 : ℝ) := by
  have result := measured_centres_comparison b c 0 0 (by norm_num [displayedBaseline, displayed])
    (by norm_num [displayedCandidate, displayed]) 1
    (by norm_num [displayedCandidate, displayedBaseline, displayed])
  refine ⟨result.2.2.1, ?_⟩
  have bound := result.2.2.2
  norm_num [point, Reading.upper, Reading.lower] at bound ⊢ <;> linarith only [bound]

theorem concrete_measured_interpretation :
    |measurement.toReal.loss (displayedCandidateMeaning.item 0) -
      measurement.toReal.loss (displayedBaselineMeaning.item 0)| ≤ 1 ∧
    measurement.toReal.error (displayedCandidateMeaning.item 0) -
      measurement.toReal.error (displayedBaselineMeaning.item 0) ≤ -(1 : ℝ) :=
  positive_interpretation_premises displayedBaselineMeaning displayedCandidateMeaning

/-- Equal decade distances can denote different additive loss differences. -/
theorem log_coordinate_distance_is_not_additive_loss_distance :
    |(1 : ℝ) - 0| = |(3 : ℝ) - 2| ∧
    |(10 : ℝ) ^ 1 - 10 ^ 0| = 9 ∧
    |(10 : ℝ) ^ 3 - 10 ^ 2| = 900 := by
  norm_num

theorem increasing_calibration_does_not_preserve_additive_tolerance :
    StrictMono (fun x : ℝ => 100 * x) ∧
    |(1 : ℝ) - 0| ≤ 1 ∧ ¬ |100 * (1 : ℝ) - 100 * 0| ≤ 1 := by
  refine ⟨?_, by norm_num, by norm_num⟩
  intro x y h
  dsimp
  linarith

#print axioms AdamW.ReportedPairedMeaning.aggregate_computed
#print axioms AdamW.ReportedPairedMeaning.setting_sample_computed
#print axioms AdamW.ReportedPairedMeaning.trajectory_eq_final_risk_of_pointwise_agreement
#print axioms AdamW.ReportedPairedMeaning.loss_tolerance_transfer
#print axioms AdamW.ReportedPairedMeaning.robust_measurement_comparison
#print axioms AdamW.ReportedPairedMeaning.selected_setting_comparison
#print axioms AdamW.ReportedPairedMeaning.measured_centres_comparison
#print axioms AdamW.ReportedPairedMeaning.cifar_selected_record_comparison
#print axioms AdamW.ReportedPairedMeaning.imageNet_selected_record_comparison
#print axioms AdamW.ReportedPairedMeaning.interpolation_does_not_entail_equal_checkpoint_losses
#print axioms AdamW.ReportedPairedMeaning.aggregate_means_do_not_determine_selected_errors
#print axioms AdamW.ReportedPairedMeaning.aggregate_mean_order_does_not_entail_minimum_order
#print axioms full_tolerance_profile
#print axioms recomputed_selection_retains_ties
#print axioms setting_aggregate_coordinates_computed
#print axioms one_setting_cannot_contain_both_methods
#print axioms displayed_comparison_without_equal_checkpoint_pair
#print axioms concrete_measured_interpretation

end AdamW.ReportedPairedMeaningChecks
