import AdamW.ReportedPairedMeaning
import Mathlib.Data.Rat.Cast.Order

/-!
Positive additive tolerances for the Section 4.3 comparison. The finite profile
retains supplied selected records. The separate numerical counterexamples satisfy
the adopted source/region/band constraints; their coordinates are not readings,
and they do not establish realizability by the historical training computation.
-/

namespace AdamW.ReportedPairedComparisonLimits

open AdamW.Execution AdamW.ReportedPairedDisplayed

/-- All tolerances for the existing rational reported-record interface, including
nonemptiness and every non-improving pair. No tolerance is chosen here. -/
theorem reported_all_tolerances (b c : ReportedPaired.Series)
    (be : ReportedPaired.ExactValues b) (ce : ReportedPaired.ExactValues c)
    (tolerance : ℚ) :
    ((ReportedPaired.actualMatched b c be ce tolerance).Nonempty ∧
      ∀ p ∈ ReportedPaired.actualMatched b c be ce tolerance,
        ce.error p.2 < be.error p.1) ↔
    (∃ t, ExperimentComparisons.minimumValue Finset.univ
        (fun p : ReportedPaired.PairIndex b c => |ce.loss p.2 - be.loss p.1|) = some t ∧
      t ≤ tolerance) ∧
    ∀ t, ExperimentComparisons.minimumValue
        (Finset.univ.filter fun p : ReportedPaired.PairIndex b c =>
          ¬ ce.error p.2 < be.error p.1)
        (fun p => |ce.loss p.2 - be.loss p.1|) = some t → tolerance < t := by
  unfold ReportedPaired.actualMatched
  exact TerminalReports.atMost_all_iff
    (Finset.univ : Finset (ReportedPaired.PairIndex b c))
    (fun p : ReportedPaired.PairIndex b c => |ce.loss p.2 - be.loss p.1|)
    (fun p : ReportedPaired.PairIndex b c => ce.error p.2 < be.error p.1) tolerance

/-- The first matching tolerance is attained. This is a finite measurement
statement, independent of the existence of an interpolated common query. -/
theorem finite_tolerance_profile {n k : ℕ}
    (b : Fin (n + 1) → ℝ) (c : Fin (k + 1) → ℝ) :
    ∃ threshold : ℝ, 0 ≤ threshold ∧
      (∀ tolerance : ℝ,
        (∃ i j, |c j - b i| ≤ tolerance) ↔ threshold ≤ tolerance) ∧
      (threshold = 0 ↔ ∃ i j, c j = b i) := by
  classical
  let distance : Fin (n + 1) × Fin (k + 1) → ℝ := fun p => |c p.2 - b p.1|
  have nonempty : (Finset.univ : Finset (Fin (n + 1) × Fin (k + 1))).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  obtain ⟨p, _, least⟩ := Finset.univ.exists_min_image distance nonempty
  have nonnegative : 0 ≤ distance p := abs_nonneg _
  have profile : ∀ tolerance : ℝ,
      (∃ i j, |c j - b i| ≤ tolerance) ↔ distance p ≤ tolerance := by
    intro tolerance
    constructor
    · rintro ⟨i, j, close⟩
      exact (least (i, j) (Finset.mem_univ _)).trans close
    · intro close
      exact ⟨p.1, p.2, close⟩
  refine ⟨distance p, nonnegative, profile, ?_⟩
  constructor
  · intro zero
    obtain ⟨i, j, close⟩ := (profile 0).mpr (by rw [zero])
    exact ⟨i, j, sub_eq_zero.mp (abs_eq_zero.mp
      (le_antisymm close (abs_nonneg _)))⟩
  · rintro ⟨i, j, same⟩
    exact le_antisymm ((profile 0).mp ⟨i, j, by simp [same]⟩) nonnegative

/-- Every admitted centre is retained, including boundary brackets. The record
interpretation, its configuration and its loss function are supplied explicitly.
The error comparison follows from the two independent ordinate bands. -/
theorem selected_tolerance_profile {Record Configuration : Type*}
    {m : ReportedPairedMeaning.Measurement Record ℝ}
    {settingOf : Record → ReportedPairedMeaning.Setting Configuration}
    {sourceB sourceC : PaperLocation} {region : Region} {readingB readingC : Reading}
    {baseline : Series sourceB region readingB} {candidate : Series sourceC region readingC}
    {calibration : ℝ → ℝ}
    (b : ReportedPairedMeaning.DisplayedMeaning m settingOf baseline calibration)
    (c : ReportedPairedMeaning.DisplayedMeaning m settingOf candidate calibration) :
    ∃ threshold : ℝ, 0 ≤ threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin (baseline.last + 1), ∃ j : Fin (candidate.last + 1),
        settingOf (b.item i) = b.setting ∧ settingOf (c.item j) = c.setting ∧
        |m.loss (c.item j) - m.loss (b.item i)| ≤ tolerance ∧
        m.error (c.item j) - m.error (b.item i) ≤
          (readingC.upper : ℝ) - (readingB.lower : ℝ)) ↔ threshold ≤ tolerance := by
  obtain ⟨threshold, nonnegative, profile, _⟩ := finite_tolerance_profile
    (fun i : Fin (baseline.last + 1) => m.loss (b.item i))
    (fun j : Fin (candidate.last + 1) => m.loss (c.item j))
  refine ⟨threshold, nonnegative, ?_⟩
  intro tolerance
  constructor
  · rintro ⟨i, j, _, _, close, _⟩
    exact (profile tolerance).mp ⟨i, j, close⟩
  · intro above
    obtain ⟨i, j, close⟩ := (profile tolerance).mpr above
    have hi : (i : ℕ) ≤ baseline.last := by omega
    have hj : (j : ℕ) ≤ candidate.last := by omega
    refine ⟨i, j, b.atSetting i hi, c.atSetting j hj, close, ?_⟩
    rw [b.errorMeaning i hi, c.errorMeaning j hj]
    exact sub_le_sub (candidate.readings j hj).2 (baseline.readings i hi).1

theorem cifar_selected_tolerance_profile {Record Configuration : Type*}
    {m : ReportedPairedMeaning.Measurement Record ℝ}
    {settingOf : Record → ReportedPairedMeaning.Setting Configuration}
    (tick0 tick1 : ℝ) (ordered : tick0 < tick1)
    {baseline : Series cifarAdamSource (cifarRegion tick0 tick1 ordered) cifarAdamReading}
    {candidate : Series cifarAdamWSource (cifarRegion tick0 tick1 ordered) cifarAdamWReading}
    {calibration : ℝ → ℝ}
    (b : ReportedPairedMeaning.DisplayedMeaning m settingOf baseline calibration)
    (c : ReportedPairedMeaning.DisplayedMeaning m settingOf candidate calibration)
    (adam : b.setting.1 = .adam) (adamw : c.setting.1 = .adamw)
    (metric : m.errorMetric = .top1) :
    b.setting.1 = .adam ∧ c.setting.1 = .adamw ∧ m.errorMetric = .top1 ∧
    ∃ threshold : ℝ, 0 ≤ threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin (baseline.last + 1), ∃ j : Fin (candidate.last + 1),
        settingOf (b.item i) = b.setting ∧ settingOf (c.item j) = c.setting ∧
        |m.loss (c.item j) - m.loss (b.item i)| ≤ tolerance ∧
        m.error (c.item j) - m.error (b.item i) ≤ -(1 / 10 : ℝ)) ↔ threshold ≤ tolerance := by
  refine ⟨adam, adamw, metric, ?_⟩
  have margin : (cifarAdamWReading.upper : ℝ) - (cifarAdamReading.lower : ℝ) =
      -(1 / 10 : ℝ) := by
    norm_num [cifarAdamWReading, cifarAdamReading, Reading.upper, Reading.lower]
  have result := selected_tolerance_profile b c
  rw [margin] at result
  exact result

theorem imageNet_selected_tolerance_profile {Record Configuration : Type*}
    {m : ReportedPairedMeaning.Measurement Record ℝ}
    {settingOf : Record → ReportedPairedMeaning.Setting Configuration}
    {baseline : Series imageNetAdamSource imageNetRegion imageNetAdamReading}
    {candidate : Series imageNetAdamWSource imageNetRegion imageNetAdamWReading}
    {calibration : ℝ → ℝ}
    (b : ReportedPairedMeaning.DisplayedMeaning m settingOf baseline calibration)
    (c : ReportedPairedMeaning.DisplayedMeaning m settingOf candidate calibration)
    (adam : b.setting.1 = .adam) (adamw : c.setting.1 = .adamw)
    (metric : m.errorMetric = .top5) :
    b.setting.1 = .adam ∧ c.setting.1 = .adamw ∧ m.errorMetric = .top5 ∧
    ∃ threshold : ℝ, 0 ≤ threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin (baseline.last + 1), ∃ j : Fin (candidate.last + 1),
        settingOf (b.item i) = b.setting ∧ settingOf (c.item j) = c.setting ∧
        |m.loss (c.item j) - m.loss (b.item i)| ≤ tolerance ∧
        m.error (c.item j) - m.error (b.item i) ≤ -(1 / 2 : ℝ)) ↔ threshold ≤ tolerance := by
  refine ⟨adam, adamw, metric, ?_⟩
  have margin : (imageNetAdamWReading.upper : ℝ) - (imageNetAdamReading.lower : ℝ) =
      -(1 / 2 : ℝ) := by
    norm_num [imageNetAdamWReading, imageNetAdamReading, Reading.upper, Reading.lower]
  have result := selected_tolerance_profile b c
  rw [margin] at result
  exact result

/-! Numerical compatibility examples. In particular, these constructors make
no assertion about the number or positions of centres in the historical images.
Calibration is an arbitrary *fixed* input; it is not rescaled to defeat a query.
-/

noncomputable def endpoints (source : PaperLocation) (region : Region) (reading : Reading) :
    Series source region reading where
  last := 1
  centre := fun i => ⟨if i = 0 then region.lower else region.upper, (reading.lower : ℝ)⟩
  increasing := by
    intro i hi
    have zero : i = 0 := by omega
    subst i
    simpa using region.lower_lt_upper
  readings := by
    intro i hi
    constructor
    · exact le_rfl
    · change (reading.lower : ℝ) ≤ (reading.upper : ℝ)
      exact Rat.cast_le.mpr reading.lower_le_upper
  leftIndex := fun _ => 0
  indexValid := by intro u hu; norm_num
  bracket := by intro u hu; simpa [Region.Contains] using hu

noncomputable def offsetCoordinate (region : Region) (i : ℕ) : ℝ :=
  if i = 0 then (3 * region.lower - region.upper) / 2
  else if i = 1 then (region.lower + region.upper) / 2
  else (3 * region.upper - region.lower) / 2

noncomputable def offsetCentres (source : PaperLocation) (region : Region) (reading : Reading) :
    Series source region reading where
  last := 2
  centre := fun i => ⟨offsetCoordinate region i, (reading.lower : ℝ)⟩
  increasing := by
    intro i hi
    have cases : i = 0 ∨ i = 1 := by omega
    rcases cases with rfl | rfl <;>
      norm_num [offsetCoordinate] <;> linarith [region.lower_lt_upper]
  readings := by
    intro i hi
    constructor
    · exact le_rfl
    · change (reading.lower : ℝ) ≤ (reading.upper : ℝ)
      exact Rat.cast_le.mpr reading.lower_le_upper
  leftIndex := fun u => if u ≤ (region.lower + region.upper) / 2 then 0 else 1
  indexValid := by
    intro u hu
    split_ifs <;> norm_num
  bracket := by
    intro u hu
    change region.lower ≤ u ∧ u ≤ region.upper at hu
    by_cases h : u ≤ (region.lower + region.upper) / 2
    · simp only [ite_eq_left h]
      norm_num [offsetCoordinate]
      constructor <;> linarith [region.lower_lt_upper, hu.1]
    · simp only [ite_eq_right h]
      norm_num [offsetCoordinate]
      constructor <;> linarith [region.lower_lt_upper, hu.2]

theorem constructed_centres_in_region (sourceB sourceC : PaperLocation)
    (region : Region) (readingB readingC : Reading) :
    region.Contains ((endpoints sourceB region readingB).centre 0).horizontal ∧
    region.Contains ((offsetCentres sourceC region readingC).centre 1).horizontal := by
  constructor
  · change region.lower ≤ region.lower ∧ region.lower ≤ region.upper
    exact ⟨le_rfl, le_of_lt region.lower_lt_upper⟩
  · change region.lower ≤ (region.lower + region.upper) / 2 ∧
      (region.lower + region.upper) / 2 ≤ region.upper
    constructor <;> linarith [region.lower_lt_upper]

/-- Both sides contain a centre in the region, but their finite centre sets
are disjoint. Boundary coverage and all ordinate bands are retained. -/
theorem constructed_centres_distinct (sourceB sourceC : PaperLocation)
    (region : Region) (readingB readingC : Reading)
    (i : Fin ((endpoints sourceB region readingB).last + 1))
    (j : Fin ((offsetCentres sourceC region readingC).last + 1)) :
    ((offsetCentres sourceC region readingC).centre j).horizontal ≠
      ((endpoints sourceB region readingB).centre i).horizontal := by
  change Fin 2 at i
  change Fin 3 at j
  intro same
  fin_cases i <;> fin_cases j <;>
    norm_num [endpoints, offsetCentres, offsetCoordinate] at same <;>
    linarith [region.lower_lt_upper]

/-- There is a whole nonempty interval of positive tolerances with no pair.
This is stronger than failure at tolerance zero, but does not choose the
paper's unspecified meaning of similarity. -/
theorem constructed_positive_tolerance_gap (sourceB sourceC : PaperLocation)
    (region : Region) (readingB readingC : Reading)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin ((endpoints sourceB region readingB).last + 1),
        ∃ j : Fin ((offsetCentres sourceC region readingC).last + 1),
        |calibration ((offsetCentres sourceC region readingC).centre j).horizontal -
          calibration ((endpoints sourceB region readingB).centre i).horizontal| ≤ tolerance) ↔
      threshold ≤ tolerance := by
  obtain ⟨threshold, nonnegative, profile, zero⟩ := finite_tolerance_profile
    (fun i : Fin ((endpoints sourceB region readingB).last + 1) =>
      calibration ((endpoints sourceB region readingB).centre i).horizontal)
    (fun j : Fin ((offsetCentres sourceC region readingC).last + 1) =>
      calibration ((offsetCentres sourceC region readingC).centre j).horizontal)
  have nonzero : threshold ≠ 0 := by
    intro h
    obtain ⟨i, j, same⟩ := zero.mp h
    exact constructed_centres_distinct sourceB sourceC region readingB readingC i j
      (increasing.injective same)
  exact ⟨threshold, lt_of_le_of_ne nonnegative (Ne.symm nonzero), profile⟩

/-- Figure 3's adopted numerical constraints allow the displayed ordering
together with failure of every measured pairing below a strictly positive
threshold, even with the supplied calibration left fixed. -/
theorem cifar_display_and_positive_tolerance_gap
    (tick0 tick1 : ℝ) (ordered : tick0 < tick1)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    (∀ u, (cifarRegion tick0 tick1 ordered).Contains u →
      (offsetCentres cifarAdamWSource (cifarRegion tick0 tick1 ordered) cifarAdamWReading).error u -
        (endpoints cifarAdamSource (cifarRegion tick0 tick1 ordered) cifarAdamReading).error u ≤
          -(1 / 10 : ℝ)) ∧
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin 2, ∃ j : Fin 3,
        |calibration ((offsetCentres cifarAdamWSource (cifarRegion tick0 tick1 ordered)
            cifarAdamWReading).centre j).horizontal -
          calibration ((endpoints cifarAdamSource (cifarRegion tick0 tick1 ordered)
            cifarAdamReading).centre i).horizontal| ≤ tolerance) ↔ threshold ≤ tolerance := by
  constructor
  · intro u inside
    exact (cifar_comparison tick0 tick1 ordered (endpoints _ _ _)
      (offsetCentres _ _ _) calibration increasing u inside).2
  · exact constructed_positive_tolerance_gap _ _ _ _ _ calibration increasing

theorem imageNet_display_and_positive_tolerance_gap
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    (∀ u, imageNetRegion.Contains u →
      (offsetCentres imageNetAdamWSource imageNetRegion imageNetAdamWReading).error u -
        (endpoints imageNetAdamSource imageNetRegion imageNetAdamReading).error u ≤ -(1 / 2 : ℝ)) ∧
    ∃ threshold : ℝ, 0 < threshold ∧ ∀ tolerance : ℝ,
      (∃ i : Fin 2, ∃ j : Fin 3,
        |calibration ((offsetCentres imageNetAdamWSource imageNetRegion
            imageNetAdamWReading).centre j).horizontal -
          calibration ((endpoints imageNetAdamSource imageNetRegion
            imageNetAdamReading).centre i).horizontal| ≤ tolerance) ↔ threshold ≤ tolerance := by
  constructor
  · intro u inside
    exact (imageNet_comparison (endpoints _ _ _) (offsetCentres _ _ _)
      calibration increasing u inside).2
  · exact constructed_positive_tolerance_gap _ _ _ _ _ calibration increasing

/-! Hypothetical setting selection. Counts and selection are mathematical
compatibility tests, not invented historical hyperparameters or observations.
The selected score is the same ordinate as the constructed selected centres.
-/

def settingDomain (method : ExperimentDesign.Method) (count : ℕ) :
    Finset (ReportedPairedMeaning.Setting ℕ) :=
  (Finset.range count).image fun i => (method, i)

def settingScore (reading : Reading) (setting : ReportedPairedMeaning.Setting ℕ) : ℚ :=
  if setting.2 = 0 then reading.lower else reading.upper + 1

theorem constructed_setting_selected (method : ExperimentDesign.Method)
    (count : ℕ) (positive : 0 < count) (reading : Reading) :
    (method, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain method count)
      (settingScore reading) id := by
  apply (ReportedPairedMeaning.selectedSettings_iff _ _ _ _).mpr
  constructor
  · exact Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr positive, rfl⟩
  · intro other member
    change reading.lower ≤ if other.2 = 0 then reading.lower else reading.upper + 1
    split_ifs
    · exact le_rfl
    · linarith [reading.lower_le_upper]

/-- Exact reported counts are used only for CIFAR. -/
theorem cifar_counts_and_selection :
    (settingDomain .adam 12).card = 12 ∧ (settingDomain .adamw 7).card = 7 ∧
    (.adam, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adam 12)
      (settingScore cifarAdamReading) id ∧
    (.adamw, 0) ∈ ReportedPairedMeaning.selectedSettings (settingDomain .adamw 7)
      (settingScore cifarAdamWReading) id := by
  exact ⟨by decide +kernel, by decide +kernel,
    constructed_setting_selected _ _ (by norm_num) _,
    constructed_setting_selected _ _ (by norm_num) _⟩

/-- Selection is computed over every declared alternative; the example has
exactly one optimum. This is a hypothetical score, not an inferred paper rule. -/
theorem constructed_selected_iff (method : ExperimentDesign.Method)
    (count : ℕ) (positive : 0 < count) (reading : Reading)
    (setting : ReportedPairedMeaning.Setting ℕ) :
    setting ∈ ReportedPairedMeaning.selectedSettings (settingDomain method count)
      (settingScore reading) id ↔ setting = (method, 0) := by
  constructor
  · intro member
    have selected := (ReportedPairedMeaning.selectedSettings_iff _ _ _ _).mp member
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp selected.1
    by_cases zero : i = 0
    · simp [zero]
    · have bound := selected.2 (method, 0)
        (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr positive, rfl⟩)
      change settingScore reading (method, i) ≤ settingScore reading (method, 0) at bound
      simp [settingScore, zero] at bound
      linarith [reading.lower_le_upper]
  · rintro rfl
    exact constructed_setting_selected method count positive reading

/-- A numerical interpretation for compatibility tests only. Its fields do
not assert a criterion evaluation, a historical setting, or an execution. -/
structure NumericalRecord where
  setting : ReportedPairedMeaning.Setting ℕ
  loss : ℝ
  errorPercent : ℝ

def numericalMeasurement (metric : ClassificationMetric) :
    ReportedPairedMeaning.Measurement NumericalRecord ℝ where
  loss := NumericalRecord.loss
  error := NumericalRecord.errorPercent
  errorMetric := metric
  errorUnit := .percent

noncomputable def numericalMeaning {source : PaperLocation} {region : Region}
    {reading : Reading} (series : Series source region reading)
    (method : ExperimentDesign.Method) (metric : ClassificationMetric)
    (calibration : ℝ → ℝ) (increasing : StrictMono calibration) :
    ReportedPairedMeaning.DisplayedMeaning (numericalMeasurement metric)
      NumericalRecord.setting series calibration where
  setting := (method, 0)
  item := fun i => ⟨(method, 0), calibration (series.centre i).horizontal,
    (series.centre i).errorPercent⟩
  atSetting := by intro i hi; rfl
  percent := rfl
  increasing := increasing
  lossMeaning := by intro i hi; rfl
  errorMeaning := by intro i hi; rfl

theorem selected_score_matches_centres (source : PaperLocation) (region : Region)
    (reading : Reading) (method : ExperimentDesign.Method) (i : ℕ) :
    (settingScore reading (method, 0) : ℝ) =
      ((endpoints source region reading).centre i).errorPercent ∧
    (settingScore reading (method, 0) : ℝ) =
      ((offsetCentres source region reading).centre i).errorPercent := by
  constructor <;> rfl

/-- For the same source and band constraints, coincident centre supports instead
give a measured pair at every nonnegative tolerance. -/
theorem aligned_centres_match (sourceB sourceC : PaperLocation)
    (region : Region) (readingB readingC : Reading) (calibration : ℝ → ℝ)
    (tolerance : ℝ) (nonnegative : 0 ≤ tolerance) :
    ∃ i : Fin 2, ∃ j : Fin 2,
      |calibration ((endpoints sourceC region readingC).centre j).horizontal -
        calibration ((endpoints sourceB region readingB).centre i).horizontal| ≤ tolerance := by
  refine ⟨0, 0, ?_⟩
  simpa [endpoints] using nonnegative

end AdamW.ReportedPairedComparisonLimits
