import AdamW.ReportedPairedComparisonLimits

/-! Mathematical regression candidates, not historical readings or executions. -/

namespace AdamW.ReportedPairedComparisonLimitsChecks

open AdamW.Execution AdamW.ReportedPairedDisplayed
open AdamW.ReportedPairedComparisonLimits

private noncomputable def cifarTestRegion : Region := cifarRegion 0 1 (by norm_num)
private noncomputable def cifarB := endpoints cifarAdamSource cifarTestRegion cifarAdamReading
private noncomputable def cifarC := offsetCentres cifarAdamWSource cifarTestRegion cifarAdamWReading
private noncomputable def imageNetB := endpoints imageNetAdamSource imageNetRegion imageNetAdamReading
private noncomputable def imageNetC := offsetCentres imageNetAdamWSource imageNetRegion imageNetAdamWReading

/-- Both examples have a measured centre on each side in the retained region.
Absence of matches does not result from an empty record domain. -/
theorem nonempty_region_record_domains :
    cifarTestRegion.Contains (cifarB.centre 0).horizontal ∧
    cifarTestRegion.Contains (cifarC.centre 1).horizontal ∧
    imageNetRegion.Contains (imageNetB.centre 0).horizontal ∧
    imageNetRegion.Contains (imageNetC.centre 1).horizontal := by
  have hc := constructed_centres_in_region cifarAdamSource cifarAdamWSource
    cifarTestRegion cifarAdamReading cifarAdamWReading
  have hi := constructed_centres_in_region imageNetAdamSource imageNetAdamWSource
    imageNetRegion imageNetAdamReading imageNetAdamWReading
  exact ⟨hc.1, hc.2, hi.1, hi.2⟩

/-- For any fixed increasing calibration, including a justified logarithmic
calibration if supplied, a positive additive tolerance can fail to match any
of the numerical selected records. No such calibration is read from this test. -/
theorem cifar_selected_records_positive_tolerance_failure
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    (settingDomain .adam 12).card = 12 ∧ (settingDomain .adamw 7).card = 7 ∧
    (.adam, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adam 12)
      (settingScore cifarAdamReading) id ∧
    (.adamw, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adamw 7)
      (settingScore cifarAdamWReading) id ∧
    ∃ tolerance : ℝ, 0 < tolerance ∧
      ¬ ∃ i : Fin 2, ∃ j : Fin 3,
        |(numericalMeasurement .top1).loss
            ((numericalMeaning cifarC .adamw .top1 calibration increasing).item j) -
          (numericalMeasurement .top1).loss
            ((numericalMeaning cifarB .adam .top1 calibration increasing).item i)| ≤ tolerance := by
  obtain ⟨threshold, positive, profile⟩ := constructed_positive_tolerance_gap
    cifarAdamSource cifarAdamWSource cifarTestRegion cifarAdamReading cifarAdamWReading
    calibration increasing
  refine ⟨cifar_counts_and_selection.1, cifar_counts_and_selection.2.1,
    cifar_counts_and_selection.2.2.1, cifar_counts_and_selection.2.2.2,
    threshold / 2, by linarith, ?_⟩
  intro pair
  have bound : threshold ≤ threshold / 2 := (profile (threshold / 2)).mp pair
  linarith

/-- Counts remain supplied parameters for ImageNet; the CIFAR counts are not
transferred. Selection is recomputed from the hypothetical scores on every
member of both nonempty domains. -/
theorem imageNet_selected_records_positive_tolerance_failure
    (countB countC : ℕ) (positiveB : 0 < countB) (positiveC : 0 < countC)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    (.adam, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adam countB)
      (settingScore imageNetAdamReading) id ∧
    (.adamw, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adamw countC)
      (settingScore imageNetAdamWReading) id ∧
    ∃ tolerance : ℝ, 0 < tolerance ∧
      ¬ ∃ i : Fin 2, ∃ j : Fin 3,
        |(numericalMeasurement .top5).loss
            ((numericalMeaning imageNetC .adamw .top5 calibration increasing).item j) -
          (numericalMeasurement .top5).loss
            ((numericalMeaning imageNetB .adam .top5 calibration increasing).item i)| ≤ tolerance := by
  obtain ⟨threshold, positive, profile⟩ := constructed_positive_tolerance_gap
    imageNetAdamSource imageNetAdamWSource imageNetRegion imageNetAdamReading imageNetAdamWReading
    calibration increasing
  refine ⟨constructed_setting_selected _ _ positiveB _,
    constructed_setting_selected _ _ positiveC _, threshold / 2, by linarith, ?_⟩
  intro pair
  have bound : threshold ≤ threshold / 2 := (profile (threshold / 2)).mp pair
  linarith

/-- Every tie would be retained by the shared selection function. In these
examples a second configuration cannot be silently substituted as optimal. -/
theorem cifar_selected_settings_are_unique (setting : ReportedPairedMeaning.Setting ℕ) :
    (setting ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adam 12)
      (settingScore cifarAdamReading) id ↔ setting = (.adam, 0)) ∧
    (setting ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adamw 7)
      (settingScore cifarAdamWReading) id ↔ setting = (.adamw, 0)) :=
  ⟨constructed_selected_iff _ _ (by norm_num) _ _,
    constructed_selected_iff _ _ (by norm_num) _ _⟩

/-- A matching pair is possible under the same source/region/band constraints.
Thus neither universal presence nor universal absence follows from those
constraints. The actual original centre set is not reconstructed here. -/
theorem both_sources_allow_matching_at_every_nonnegative_tolerance
    (calibration : ℝ → ℝ) (tolerance : ℝ) (nonnegative : 0 ≤ tolerance) :
    (∃ i : Fin 2, ∃ j : Fin 2,
      |calibration ((endpoints cifarAdamWSource cifarTestRegion cifarAdamWReading).centre j).horizontal -
        calibration ((endpoints cifarAdamSource cifarTestRegion cifarAdamReading).centre i).horizontal| ≤
          tolerance) ∧
    (∃ i : Fin 2, ∃ j : Fin 2,
      |calibration ((endpoints imageNetAdamWSource imageNetRegion imageNetAdamWReading).centre j).horizontal -
        calibration ((endpoints imageNetAdamSource imageNetRegion imageNetAdamReading).centre i).horizontal| ≤
          tolerance) :=
  ⟨aligned_centres_match _ _ _ _ _ calibration tolerance nonnegative,
    aligned_centres_match _ _ _ _ _ calibration tolerance nonnegative⟩

/-- These source-specific selected-record theorems elaborate with the same
measurement function and explicit Top-1 / Top-5 distinction. -/
example (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    ∃ threshold : ℝ, 0 ≤ threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin 2, ∃ j : Fin 3,
        NumericalRecord.setting
          ((numericalMeaning cifarB .adam .top1 calibration increasing).item i) = (.adam, 0) ∧
        NumericalRecord.setting
          ((numericalMeaning cifarC .adamw .top1 calibration increasing).item j) = (.adamw, 0) ∧
        |calibration (cifarC.centre j).horizontal - calibration (cifarB.centre i).horizontal| ≤ tolerance ∧
        (cifarC.centre j).errorPercent - (cifarB.centre i).errorPercent ≤ -(1 / 10 : ℝ)) ↔
      threshold ≤ tolerance := by
  exact (cifar_selected_tolerance_profile 0 1 (by norm_num)
    (numericalMeaning cifarB .adam .top1 calibration increasing)
    (numericalMeaning cifarC .adamw .top1 calibration increasing) rfl rfl rfl).2.2.2

#print axioms AdamW.ReportedPairedComparisonLimits.reported_all_tolerances
#print axioms AdamW.ReportedPairedComparisonLimits.finite_tolerance_profile
#print axioms AdamW.ReportedPairedComparisonLimits.cifar_selected_tolerance_profile
#print axioms AdamW.ReportedPairedComparisonLimits.imageNet_selected_tolerance_profile
#print axioms AdamW.ReportedPairedComparisonLimits.cifar_display_and_positive_tolerance_gap
#print axioms AdamW.ReportedPairedComparisonLimits.imageNet_display_and_positive_tolerance_gap
#print axioms AdamW.ReportedPairedComparisonLimits.constructed_selected_iff
#print axioms cifar_selected_records_positive_tolerance_failure
#print axioms imageNet_selected_records_positive_tolerance_failure

end AdamW.ReportedPairedComparisonLimitsChecks
