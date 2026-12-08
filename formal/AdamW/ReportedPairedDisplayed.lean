import AdamW.ExecutionReported
import Mathlib.Data.Real.Basic

/-!
Conditional comparisons of displayed centre sequences. Ordinates are percentages.
Interpolation is computed in printed horizontal coordinates before calibration.
Source strings identify the intended evidence; they do not prove its interpretation.
-/

namespace AdamW.ReportedPairedDisplayed

open AdamW.Execution

def errorUnit : ReportedUnit := .percent

/-- Rational reading bounds interpreted over a real ordinate. -/
def Admitted (reading : Reading) (value : ℝ) : Prop :=
  (reading.lower : ℝ) ≤ value ∧ value ≤ (reading.upper : ℝ)

structure Centre where
  horizontal : ℝ
  errorPercent : ℝ

structure Region where
  lower : ℝ
  upper : ℝ
  lower_lt_upper : lower < upper

def Region.Contains (region : Region) (u : ℝ) : Prop :=
  region.lower ≤ u ∧ u ≤ region.upper

theorem Region.nonempty (region : Region) : ∃ u, region.Contains u :=
  ⟨region.lower, le_rfl, le_of_lt region.lower_lt_upper⟩

/-- Linear interpolation of the ordinates in printed horizontal coordinates. -/
noncomputable def interpolate (left right : Centre) (u : ℝ) : ℝ :=
  (1 - (u - left.horizontal) / (right.horizontal - left.horizontal)) *
      left.errorPercent +
    ((u - left.horizontal) / (right.horizontal - left.horizontal)) *
      right.errorPercent

theorem interpolation_weight_bounds (left right : Centre) (u : ℝ)
    (positive : left.horizontal < right.horizontal)
    (bracket : left.horizontal ≤ u ∧ u ≤ right.horizontal) :
    0 ≤ (u - left.horizontal) / (right.horizontal - left.horizontal) ∧
      (u - left.horizontal) / (right.horizontal - left.horizontal) ≤ 1 := by
  have hd : 0 < right.horizontal - left.horizontal := sub_pos.mpr positive
  constructor
  · exact div_nonneg (sub_nonneg.mpr bracket.1) (le_of_lt hd)
  · apply (div_le_iff₀ hd).2
    linarith [bracket.2]

/-- No overshoot follows from the computation and endpoint bounds. -/
theorem interpolate_bounds (left right : Centre) (u lower upper : ℝ)
    (positive : left.horizontal < right.horizontal)
    (bracket : left.horizontal ≤ u ∧ u ≤ right.horizontal)
    (leftBounds : lower ≤ left.errorPercent ∧ left.errorPercent ≤ upper)
    (rightBounds : lower ≤ right.errorPercent ∧ right.errorPercent ≤ upper) :
    lower ≤ interpolate left right u ∧ interpolate left right u ≤ upper := by
  obtain ⟨ht0, ht1⟩ := interpolation_weight_bounds left right u positive bracket
  let t := (u - left.horizontal) / (right.horizontal - left.horizontal)
  have ht : 0 ≤ t := ht0
  have hc : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hll := mul_nonneg hc (sub_nonneg.mpr leftBounds.1)
  have hrl := mul_nonneg ht (sub_nonneg.mpr rightBounds.1)
  have hlu := mul_nonneg hc (sub_nonneg.mpr leftBounds.2)
  have hru := mul_nonneg ht (sub_nonneg.mpr rightBounds.2)
  change lower ≤ (1 - t) * left.errorPercent + t * right.errorPercent ∧
    (1 - t) * left.errorPercent + t * right.errorPercent ≤ upper
  constructor
  · nlinarith only [hll, hrl]
  · nlinarith only [hlu, hru]

theorem interpolate_no_overshoot (left right : Centre) (u : ℝ)
    (positive : left.horizontal < right.horizontal)
    (bracket : left.horizontal ≤ u ∧ u ≤ right.horizontal) :
    min left.errorPercent right.errorPercent ≤ interpolate left right u ∧
      interpolate left right u ≤ max left.errorPercent right.errorPercent :=
  interpolate_bounds left right u _ _ positive bracket
    ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩

/-- For queries in the declared region, only indices 0 through `last` are used.
The caller must associate these
centres, with no omitted intervening centres, to the designated displayed layer.
Coverage and endpoint readings are separate from any comparison conclusion. -/
structure Series (source : PaperLocation) (region : Region) (reading : Reading) where
  last : ℕ
  centre : ℕ → Centre
  increasing : ∀ i, i < last → (centre i).horizontal < (centre (i + 1)).horizontal
  readings : ∀ i, i ≤ last → Admitted reading (centre i).errorPercent
  leftIndex : ℝ → ℕ
  indexValid : ∀ u, region.Contains u → leftIndex u < last
  bracket : ∀ u, region.Contains u →
    (centre (leftIndex u)).horizontal ≤ u ∧
      u ≤ (centre (leftIndex u + 1)).horizontal

noncomputable def Series.error {source : PaperLocation} {region : Region}
    {reading : Reading} (series : Series source region reading) (u : ℝ) : ℝ :=
  interpolate (series.centre (series.leftIndex u))
    (series.centre (series.leftIndex u + 1)) u

theorem Series.error_admitted {source : PaperLocation} {region : Region}
    {reading : Reading} (series : Series source region reading)
    (u : ℝ) (inside : region.Contains u) : Admitted reading (series.error u) := by
  have hi := series.indexValid u inside
  have hl := series.readings (series.leftIndex u) (Nat.le_of_lt hi)
  have hr := series.readings (series.leftIndex u + 1) (by omega)
  exact interpolate_bounds _ _ u _ _
    (series.increasing _ hi) (series.bracket u inside) hl hr

/-- Calibration changes only the horizontal coordinate, after interpolation. -/
noncomputable def Series.calibratedPoint {source : PaperLocation} {region : Region}
    {reading : Reading} (series : Series source region reading)
    (calibration : ℝ → ℝ) (u : ℝ) : ℝ × ℝ :=
  (calibration u, series.error u)

theorem calibrated_equality_iff (calibration : ℝ → ℝ)
    (increasing : StrictMono calibration) (u v : ℝ) :
    calibration u = calibration v ↔ u = v := by
  constructor
  · intro same
    exact increasing.injective same
  · intro same
    rw [same]

theorem recalibration_preserves_equality (f g : ℝ → ℝ)
    (hf : StrictMono f) (hg : StrictMono g) (u v : ℝ) :
    (f u = f v) ↔ (g u = g v) := by
  rw [calibrated_equality_iff f hf, calibrated_equality_iff g hg]

theorem recalibration_preserves_error {source : PaperLocation} {region : Region}
    {reading : Reading} (series : Series source region reading)
    (f g : ℝ → ℝ) (u : ℝ) :
    (series.calibratedPoint f u).2 = (series.calibratedPoint g u).2 := rfl

theorem comparison {sourceA sourceW : PaperLocation} {region : Region}
    {readingA readingW : Reading}
    (adam : Series sourceA region readingA) (adamW : Series sourceW region readingW)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration)
    (u : ℝ) (inside : region.Contains u) :
    (adamW.calibratedPoint calibration u).1 = (adam.calibratedPoint calibration u).1 ∧
      (adamW.calibratedPoint calibration u).2 - (adam.calibratedPoint calibration u).2 ≤
        (readingW.upper : ℝ) - (readingA.lower : ℝ) := by
  have ha := adam.error_admitted u inside
  have hw := adamW.error_admitted u inside
  constructor
  · exact (calibrated_equality_iff calibration increasing u u).2 rfl
  · exact sub_le_sub hw.2 ha.1

def cifarAdamSource : PaperLocation where
  paper := "arXiv:1711.05101v3"
  file := "Adam_AdamWR2_4_fixed.pdf"
  sha256 := "e6b7d7dbde15503cf0d6d3d33e0a25e1d8360d9cfb0ba1ddeaed83237b452f12"
  item := "Figure 3 bottom right; filled black-bordered red Adam centres"

def cifarAdamWSource : PaperLocation :=
  { cifarAdamSource with
    item := "Figure 3 bottom right; filled black-bordered blue AdamW centres" }

def imageNetAdamSource : PaperLocation where
  paper := "arXiv:1711.05101v3"
  file := "ImageNetAdam_AdamWR2_2.pdf"
  sha256 := "0aa4106fcc895f61925e43dd4d995394191d21f3ab018edbf62af4e48f9c763d"
  item := "Supplement Figure 4 bottom right; filled red Adam centres"

def imageNetAdamWSource : PaperLocation :=
  { imageNetAdamSource with
    item := "Supplement Figure 4 bottom right; filled blue AdamW centres" }

def cifarAdamReading : Reading :=
  .figure (350 / 100) (380 / 100) (by norm_num)
    "Percent; filled red centres including region-boundary brackets; conditional visual enclosure"

def cifarAdamWReading : Reading :=
  .figure (310 / 100) (340 / 100) (by norm_num)
    "Percent; filled blue centres including region-boundary brackets; conditional visual enclosure"

def imageNetAdamReading : Reading :=
  .figure 18 20 (by norm_num)
    "Percent Top-5 error; red centres including region-boundary brackets; conditional visual enclosure"

def imageNetAdamWReading : Reading :=
  .figure (155 / 10) (175 / 10) (by norm_num)
    "Percent Top-5 error; blue centres including region-boundary brackets; conditional visual enclosure"

/-- `tick0` and `tick1` are the printed positions labelled 10^-4 and 10^-3.
Their identification in the raster is an external reading premise. -/
noncomputable def cifarRegion (tick0 tick1 : ℝ) (ordered : tick0 < tick1) : Region where
  lower := tick0
  upper := (tick0 + tick1) / 2
  lower_lt_upper := by linarith

/-- Printed frame coordinate, with the left and right frame at 0 and 1. -/
noncomputable def imageNetRegion : Region where
  lower := 1 / 5
  upper := 3 / 10
  lower_lt_upper := by norm_num

theorem cifar_comparison (tick0 tick1 : ℝ) (ordered : tick0 < tick1)
    (adam : Series cifarAdamSource (cifarRegion tick0 tick1 ordered) cifarAdamReading)
    (adamW : Series cifarAdamWSource (cifarRegion tick0 tick1 ordered) cifarAdamWReading)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    ∀ u, (cifarRegion tick0 tick1 ordered).Contains u →
      (adamW.calibratedPoint calibration u).1 = (adam.calibratedPoint calibration u).1 ∧
        (adamW.calibratedPoint calibration u).2 - (adam.calibratedPoint calibration u).2 ≤
          -(1 / 10 : ℝ) := by
  intro u inside
  have h := comparison adam adamW calibration increasing u inside
  refine ⟨h.1, h.2.trans ?_⟩
  norm_num [cifarAdamReading, cifarAdamWReading, Reading.lower, Reading.upper]

theorem imageNet_comparison
    (adam : Series imageNetAdamSource imageNetRegion imageNetAdamReading)
    (adamW : Series imageNetAdamWSource imageNetRegion imageNetAdamWReading)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    ∀ u, imageNetRegion.Contains u →
      (adamW.calibratedPoint calibration u).1 = (adam.calibratedPoint calibration u).1 ∧
        (adamW.calibratedPoint calibration u).2 - (adam.calibratedPoint calibration u).2 ≤
          -(1 / 2 : ℝ) := by
  intro u inside
  have h := comparison adam adamW calibration increasing u inside
  refine ⟨h.1, h.2.trans ?_⟩
  norm_num [imageNetAdamReading, imageNetAdamWReading, Reading.lower, Reading.upper]

end AdamW.ReportedPairedDisplayed
