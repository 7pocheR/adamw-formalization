import AdamW.ReportedNormalizationTransfer
import AdamW.ReportedSurface

/-!
Focused checks of the ImageNet32x32 transfer and cross-optimizer construction
(`ReportedNormalizationTransfer`):

* coordinates, including the different learning-rate multipliers of AdamW (0.01)
  and SGDW (1), the shared decay axis and the budgets 1, 16 and 64 epochs;
* meanings: Top-5 percent on ImageNet32x32, AdamW versus SGDW, the normalized
  convention, the column endpoint budget with the run horizon left open; and
  discriminating metric and method cases;
* all 252 readings within 0 to 100 percent, and every marker position;
* the exact possible cells and their relation to the markers. Five panels have
  every possible cell marked; S3-I1-SGDW has the possible cell (1, 5) unmarked;
* the possible decay sets, their cross-optimizer intersections and the two
  printed example values, without assigning those values to an optimizer;
* the transferred values, and attainment of both ends of all six AdamW excess
  intervals by admitted full tables. The reported-input table's 45/16 is not
  attained.

Witness tables are admitted candidates, not historical executions.
-/

namespace AdamW.ReportedNormalizationTransferChecks

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedNormalizationCifar
open AdamW.ReportedNormalizationTransfer

/-! ## Coordinates, multipliers and budgets -/

theorem declared_coordinates :
    List.ofFn S3ImageNet.budget = [1, 16, 64] ∧
    List.ofFn S3ImageNet.adamwLearningRate =
      [(1 / 2) * (1 / 100), (1 / 4) * (1 / 100), (1 / 8) * (1 / 100), (1 / 16) * (1 / 100),
        (1 / 32) * (1 / 100), (1 / 64) * (1 / 100)] ∧
    List.ofFn S3ImageNet.sgdwLearningRate = [1 / 2, 1 / 4, 1 / 8, 1 / 16, 1 / 32, 1 / 64] ∧
    List.ofFn S3ImageNet.decay = [0, 1 / 160, 1 / 80, 1 / 40, 1 / 20, 1 / 10, 1 / 5] := by
  decide +kernel

/-- The two learning-rate axes differ by the factor 100 at every index, so an index
denotes different rates for the two optimizers. -/
theorem rate_multipliers :
    (∀ a : Fin 6, S3ImageNet.adamwLearningRate a * 100 = S3ImageNet.sgdwLearningRate a) ∧
    (∀ a : Fin 6, S3ImageNet.adamwLearningRate a ≠ S3ImageNet.sgdwLearningRate a) := by
  decide +kernel

/-! ## Meanings -/

theorem meanings_retained (t : Fin 3) (D : CellDomain) :
    (S3ImageNet.adamwMeaning t D).metric = .top5 ∧ (S3ImageNet.sgdwMeaning t D).metric = .top5 ∧
    (S3ImageNet.adamwMeaning t D).unit = .percent ∧ (S3ImageNet.sgdwMeaning t D).unit = .percent ∧
    (S3ImageNet.adamwMeaning t D).method = .adamw ∧ (S3ImageNet.sgdwMeaning t D).method = .sgdw ∧
    (S3ImageNet.adamwMeaning t D).conventions = some [.normalizedDecay] ∧
    (S3ImageNet.sgdwMeaning t D).conventions = some [.normalizedDecay] ∧
    (S3ImageNet.adamwMeaning t D).evaluation = Paper.imagenet32Test ∧
    (S3ImageNet.sgdwMeaning t D).evaluation = Paper.imagenet32Test ∧
    (S3ImageNet.adamwMeaning t D).plan.endpointBudget = some (S3ImageNet.budget t) ∧
    (S3ImageNet.sgdwMeaning t D).plan.endpointBudget = some (S3ImageNet.budget t) ∧
    (S3ImageNet.adamwMeaning t D).plan.horizon = none ∧
    (S3ImageNet.sgdwMeaning t D).plan.horizon = none ∧
    (S3ImageNet.adamwMeaning t D).plan.rule = some .finalEligible ∧
    (S3ImageNet.adamwMeaning t D).conditions.firstBlockWidth = some 64 ∧
    (S3ImageNet.adamwMeaning t D).learningRates = .values (List.ofFn S3ImageNet.adamwLearningRate) ∧
    (S3ImageNet.sgdwMeaning t D).learningRates = .values (List.ofFn S3ImageNet.sgdwLearningRate) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Discriminating cases: the method separates the AdamW and SGDW meanings, and
the metric separates the ImageNet32x32 meanings from the CIFAR-10 normalized
meanings. -/
theorem meanings_discriminate (t u : Fin 3) (D E : CellDomain) :
    S3ImageNet.adamwMeaning t D ≠ S3ImageNet.sgdwMeaning t E ∧
      S3ImageNet.adamwMeaning t D ≠ S3Cifar.normMeaning u E := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hm : (AdamW.ExperimentDesign.Method.adamw) = AdamW.ExperimentDesign.Method.sgdw :=
      congrArg MeasurementMeaning.method h
    exact absurd hm (by decide)
  · have hm : AdamW.ClassificationMetric.top5 = AdamW.ClassificationMetric.top1 :=
      congrArg MeasurementMeaning.metric h
    exact absurd hm (by decide)

/-! ## Readings and markers -/

/-- Every one of the 252 readings lies within 0 to 100 percent. -/
theorem readings_percent :
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 7),
      0 ≤ (S3ImageNet.adamwReadings t a d).lower ∧ (S3ImageNet.adamwReadings t a d).upper ≤ 100) ∧
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 7),
      0 ≤ (S3ImageNet.sgdwReadings t a d).lower ∧ (S3ImageNet.sgdwReadings t a d).upper ≤ 100) := by
  decide +kernel

/-- The marked cells (learning-rate index, decay index) of the three AdamW panels. -/
theorem adamw_marker_positions :
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.adamwCircled 0 c.1 c.2 = true) =
      {(0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4)} ∧
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.adamwCircled 1 c.1 c.2 = true) =
      {(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3)} ∧
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.adamwCircled 2 c.1 c.2 = true) =
      {(0, 4), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2)} := by
  decide +kernel

/-- The marked cells of the three SGDW panels. -/
theorem sgdw_marker_positions :
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.sgdwCircled 0 c.1 c.2 = true) =
      {(0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)} ∧
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.sgdwCircled 1 c.1 c.2 = true) =
      {(0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3)} ∧
    (Finset.univ.filter fun c : Fin 6 × Fin 7 => S3ImageNet.sgdwCircled 2 c.1 c.2 = true) =
      {(1, 3), (1, 4), (2, 3), (2, 4), (3, 2), (3, 3), (3, 4), (4, 2), (4, 3), (5, 2)} := by
  decide +kernel

/-! ## Possible cells and their relation to the markers -/

theorem adamw_possible_cells :
    possibleMinimizers (S3ImageNet.adamwReadings 0) =
      {(0, 3), (0, 4), (1, 1), (1, 2), (1, 3), (1, 4)} ∧
    possibleMinimizers (S3ImageNet.adamwReadings 1) = {(1, 3), (1, 4), (2, 2), (2, 3)} ∧
    possibleMinimizers (S3ImageNet.adamwReadings 2) =
      {(1, 3), (1, 4), (2, 3), (2, 4), (3, 2), (3, 3)} := by
  decide +kernel

theorem sgdw_possible_cells :
    possibleMinimizers (S3ImageNet.sgdwReadings 0) =
      {(0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4)} ∧
    possibleMinimizers (S3ImageNet.sgdwReadings 1) =
      {(0, 3), (0, 4), (1, 3), (1, 4), (2, 2), (2, 3), (2, 4), (3, 2), (3, 3)} ∧
    possibleMinimizers (S3ImageNet.sgdwReadings 2) =
      {(1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 3)} := by
  decide +kernel

/-- In five panels every possible cell is marked. In S3-I1-SGDW the possible cell
(1, 5) is not marked. The markers are reported data. This relation neither ranks
the marked cells nor identifies the historical minimizer. -/
theorem possible_cells_and_markers :
    (∀ t : Fin 3, ∀ c : Fin 6 × Fin 7,
      c ∈ possibleMinimizers (S3ImageNet.adamwReadings t) →
        S3ImageNet.adamwCircled t c.1 c.2 = true) ∧
    (∀ c : Fin 6 × Fin 7, c ∈ possibleMinimizers (S3ImageNet.sgdwReadings 1) →
      S3ImageNet.sgdwCircled 1 c.1 c.2 = true) ∧
    (∀ c : Fin 6 × Fin 7, c ∈ possibleMinimizers (S3ImageNet.sgdwReadings 2) →
      S3ImageNet.sgdwCircled 2 c.1 c.2 = true) ∧
    ((1, 5) : Fin 6 × Fin 7) ∈ possibleMinimizers (S3ImageNet.sgdwReadings 0) ∧
    S3ImageNet.sgdwCircled 0 1 5 = false := by
  decide +kernel

/-! ## Possible decay sets across optimizers -/

/-- The possible decay sets of the two optimizers intersect at every budget:
{1/160, 1/80, 1/40, 1/20} at 1 epoch, {1/80, 1/40, 1/20} at 16 epochs and
{1/40, 1/20} at 64 epochs (decay indices). An intersection does not make the
actual decays equal (`cross_optimizer_not_entailed`). -/
theorem possible_decay_intersections :
    possibleDecays (S3ImageNet.adamwReadings 0) ∩ possibleDecays (S3ImageNet.sgdwReadings 0) =
      {1, 2, 3, 4} ∧
    possibleDecays (S3ImageNet.adamwReadings 1) ∩ possibleDecays (S3ImageNet.sgdwReadings 1) =
      {2, 3, 4} ∧
    possibleDecays (S3ImageNet.adamwReadings 2) ∩ possibleDecays (S3ImageNet.sgdwReadings 2) =
      {3, 4} := by
  rw [adamw1_possibleDecays, sgdw1_possibleDecays, adamw16_possibleDecays, sgdw16_possibleDecays,
    adamw64_possibleDecays, sgdw64_possibleDecays]
  decide +kernel

/-- The printed examples 0.025 and 0.05 (TeX line 992) are the decays with indices
3 and 4. Each is a possible decay of both optimizers at every budget. The printed
text does not assign either example to an optimizer, and neither does this check. -/
theorem printed_examples :
    S3ImageNet.decay 3 = 25 / 1000 ∧ S3ImageNet.decay 4 = 5 / 100 ∧
    (∀ t : Fin 3, (3 : Fin 7) ∈ possibleDecays (S3ImageNet.adamwReadings t) ∧
      (3 : Fin 7) ∈ possibleDecays (S3ImageNet.sgdwReadings t) ∧
      (4 : Fin 7) ∈ possibleDecays (S3ImageNet.adamwReadings t) ∧
      (4 : Fin 7) ∈ possibleDecays (S3ImageNet.sgdwReadings t)) := by
  decide +kernel

/-! ## Transferred values and the exact excess intervals -/

/-- The transferred values are located by value on the ImageNet32x32 axis: CIFAR-10
normalized decay index 2 (1/20) is ImageNet32x32 index 4, and CIFAR-10 index 3
(1/10) is ImageNet32x32 index 5. -/
theorem transferred_values :
    S3ImageNet.decay 4 = S3Cifar.normDecay 2 ∧ S3ImageNet.decay 5 = S3Cifar.normDecay 3 ∧
      S3ImageNet.decay 4 = 1 / 20 ∧ S3ImageNet.decay 5 = 1 / 10 := by
  decide +kernel

/-- Both ends of the 1-epoch intervals are attained by admitted full tables: the
table favoring the column (column at lower ends, other cells at upper ends) and
the table disfavoring it. -/
theorem excess_attained_1 :
    ReportedSurface.Admitted (S3ImageNet.adamwReadings 0)
        (ReportedSurface.favoring (S3ImageNet.adamwReadings 0) 4) ∧
    ReportedSurface.Admitted (S3ImageNet.adamwReadings 0)
        (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 0) 4) ∧
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 0) 4) 4 = 0 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 0) 4) 4 = 15 / 8 ∧
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 0) 5) 5 = 15 / 16 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 0) 5) 5 = 105 / 16 := by
  refine ⟨ReportedSurface.admitted_favoring _ _, ReportedSurface.admitted_disfavoring _ _, ?_⟩
  decide +kernel

theorem excess_attained_16 :
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 1) 4) 4 = 0 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 1) 4) 4 = 25 / 32 ∧
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 1) 5) 5 = 75 / 32 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 1) 5) 5 = 55 / 16 := by
  decide +kernel

theorem excess_attained_64 :
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 2) 4) 4 = 0 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 2) 4) 4 = 9 / 32 ∧
    transferExcess (ReportedSurface.favoring (S3ImageNet.adamwReadings 2) 5) 5 = 27 / 32 ∧
    transferExcess (ReportedSurface.disfavoring (S3ImageNet.adamwReadings 2) 5) 5 = 45 / 32 := by
  decide +kernel

/-- The reported-input table's upper end 45/16 for decay 1/20 at 1 epoch is sound
but not attained: every admitted table has excess at most 15/8 < 45/16. -/
theorem census_bound_not_attained (s : Fin 6 → Fin 7 → ℚ)
    (hadm : ∀ a d, (S3ImageNet.adamwReadings 0 a d).Admits (s a d)) :
    transferExcess s 4 < 45 / 16 := by
  have h := (adamw1_excess20 s hadm).2
  linarith

end AdamW.ReportedNormalizationTransferChecks
