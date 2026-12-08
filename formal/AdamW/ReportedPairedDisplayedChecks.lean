import AdamW.ReportedPairedDisplayed

/-!
Synthetic mathematical checks, not transcriptions of historical centre records.
Source parameters below demonstrate consistency of the conditional interfaces;
they do not assert that the synthetic coordinates occur in either paper figure.
-/

namespace AdamW.ReportedPairedDisplayedChecks

open AdamW.Execution AdamW.ReportedPairedDisplayed

private noncomputable def constantSeries (source : PaperLocation) (region : Region)
    (reading : Reading) (value : ℝ) (admitted : Admitted reading value) :
    Series source region reading where
  last := 1
  centre := fun i =>
    { horizontal := if i = 0 then region.lower else region.upper
      errorPercent := value }
  increasing := by
    intro i hi
    have hz : i = 0 := by omega
    subst i
    simpa using region.lower_lt_upper
  readings := by
    intro i hi
    exact admitted
  leftIndex := fun _ => 0
  indexValid := by
    intro u inside
    norm_num
  bracket := by
    intro u inside
    simpa [Region.Contains] using inside

private theorem constantSeries_error (source : PaperLocation) (region : Region)
    (reading : Reading) (value : ℝ) (admitted : Admitted reading value) (u : ℝ) :
    (constantSeries source region reading value admitted).error u = value := by
  dsimp [Series.error, constantSeries, interpolate]
  ring

private noncomputable def syntheticCifarAdam :
    Series cifarAdamSource (cifarRegion 0 2 (by norm_num)) cifarAdamReading :=
  constantSeries _ _ _ (350 / 100)
    (by norm_num [Admitted, cifarAdamReading, Reading.lower, Reading.upper])

private noncomputable def syntheticCifarAdamW :
    Series cifarAdamWSource (cifarRegion 0 2 (by norm_num)) cifarAdamWReading :=
  constantSeries _ _ _ (340 / 100)
    (by norm_num [Admitted, cifarAdamWReading, Reading.lower, Reading.upper])

private noncomputable def syntheticImageNetAdam :
    Series imageNetAdamSource imageNetRegion imageNetAdamReading :=
  constantSeries _ _ _ 18
    (by norm_num [Admitted, imageNetAdamReading, Reading.lower, Reading.upper])

private noncomputable def syntheticImageNetAdamW :
    Series imageNetAdamWSource imageNetRegion imageNetAdamWReading :=
  constantSeries _ _ _ (175 / 10)
    (by norm_num [Admitted, imageNetAdamWReading, Reading.lower, Reading.upper])

theorem synthetic_premises_inhabited :
    Nonempty (Series cifarAdamSource (cifarRegion 0 2 (by norm_num)) cifarAdamReading) ∧
    Nonempty (Series cifarAdamWSource (cifarRegion 0 2 (by norm_num)) cifarAdamWReading) ∧
    Nonempty (Series imageNetAdamSource imageNetRegion imageNetAdamReading) ∧
    Nonempty (Series imageNetAdamWSource imageNetRegion imageNetAdamWReading) :=
  ⟨⟨syntheticCifarAdam⟩, ⟨syntheticCifarAdamW⟩,
    ⟨syntheticImageNetAdam⟩, ⟨syntheticImageNetAdamW⟩⟩

/-- Interior queries, not merely endpoint or empty-domain witnesses. -/
theorem regions_have_interior_queries :
    (cifarRegion 0 2 (by norm_num)).lower < (1 / 2 : ℝ) ∧
    (1 / 2 : ℝ) < (cifarRegion 0 2 (by norm_num)).upper ∧
    imageNetRegion.lower < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) < imageNetRegion.upper := by
  norm_num [cifarRegion, imageNetRegion]

theorem synthetic_cifar_terminal :
    ∀ u, (cifarRegion 0 2 (by norm_num)).Contains u →
      (syntheticCifarAdamW.calibratedPoint (fun x => x + 1) u).1 =
          (syntheticCifarAdam.calibratedPoint (fun x => x + 1) u).1 ∧
        (syntheticCifarAdamW.calibratedPoint (fun x => x + 1) u).2 -
          (syntheticCifarAdam.calibratedPoint (fun x => x + 1) u).2 ≤ -(1 / 10 : ℝ) := by
  exact cifar_comparison 0 2 (by norm_num) syntheticCifarAdam syntheticCifarAdamW
    (fun x => x + 1) (by intro x y h; dsimp; linarith)

theorem synthetic_imageNet_terminal :
    ∀ u, imageNetRegion.Contains u →
      (syntheticImageNetAdamW.calibratedPoint (fun x => x + 1) u).1 =
          (syntheticImageNetAdam.calibratedPoint (fun x => x + 1) u).1 ∧
        (syntheticImageNetAdamW.calibratedPoint (fun x => x + 1) u).2 -
          (syntheticImageNetAdam.calibratedPoint (fun x => x + 1) u).2 ≤ -(1 / 2 : ℝ) := by
  exact imageNet_comparison syntheticImageNetAdam syntheticImageNetAdamW
    (fun x => x + 1) (by intro x y h; dsimp; linarith)

/-- The accepted bands alone permit equality at both terminal margins. -/
theorem margins_are_attainable (u : ℝ) :
    syntheticCifarAdamW.error u - syntheticCifarAdam.error u = -(1 / 10 : ℝ) ∧
      syntheticImageNetAdamW.error u - syntheticImageNetAdam.error u = -(1 / 2 : ℝ) := by
  dsimp [syntheticCifarAdamW, syntheticCifarAdam, syntheticImageNetAdamW,
    syntheticImageNetAdam, Series.error, constantSeries, interpolate]
  constructor <;> ring

/-- Interpolation depends on the horizontal query, not just on endpoint bands. -/
theorem nonconstant_segment_computation :
    interpolate ⟨0, 0⟩ ⟨2, 2⟩ (1 / 2) = (1 / 2 : ℝ) ∧
      interpolate ⟨0, 0⟩ ⟨2, 2⟩ (3 / 2) = (3 / 2 : ℝ) := by
  norm_num [interpolate]

/-- Removing the bracketing hypothesis permits overshoot. -/
theorem extrapolation_not_covered :
    interpolate ⟨0, 0⟩ ⟨1, 1⟩ 2 > (1 : ℝ) := by
  norm_num [interpolate]

theorem zero_width_not_positive (x : ℝ) : ¬ x < x := lt_irrefl x

theorem distinct_queries_not_equal_loss (f : ℝ → ℝ) (hf : StrictMono f)
    (u v : ℝ) (different : u ≠ v) : f u ≠ f v := by
  intro same
  exact different (hf.injective same)

/-- Re-interpolating after a nonlinear horizontal change is a different operation. -/
theorem nonlinear_reinterpolation_changes_error :
    interpolate ⟨0, 0⟩ ⟨2, 2⟩ 1 = (1 : ℝ) ∧
      interpolate ⟨0 ^ 3, 0⟩ ⟨2 ^ 3, 2⟩ (1 ^ 3) = (1 / 4 : ℝ) := by
  norm_num [interpolate]

theorem percent_unit_fixed : errorUnit = ReportedUnit.percent := rfl

#print axioms AdamW.ReportedPairedDisplayed.interpolate_bounds
#print axioms AdamW.ReportedPairedDisplayed.cifar_comparison
#print axioms AdamW.ReportedPairedDisplayed.imageNet_comparison
#print axioms AdamW.ReportedPairedDisplayed.recalibration_preserves_equality
#print axioms synthetic_premises_inhabited

end AdamW.ReportedPairedDisplayedChecks
