import AdamW.ReportedNormalizationCifar

/-!
Focused checks of the CIFAR-10 normalization comparison
(`ReportedNormalizationCifar`):

* the declared coordinates are the printed values times the axis multipliers,
  and the budgets are 25, 100 and 400 epochs;
* the 100-epoch raw panel is the existing `S3C100Raw` module, unchanged;
* every meaning retains AdamW, Top-1 percent, the final value at the precise
  budget, 26 2x64d, and the raw or normalized convention;
* all 180 readings, and hence all admitted tables, lie within 0 to 100 percent;
* the exact possible cells of each panel;
* ten printed circle flags per panel, with every possible minimizer marked;
* distinct raw/normalized conventions and distinct 25/100-epoch budgets;
* the bounded witness of the 100-to-400 raw non-entailment, explicitly.

Witness tables are admitted candidates, not historical executions.
-/

namespace AdamW.ReportedNormalizationCifarChecks

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedNormalizationCifar

/-! ## Coordinates, reuse and meanings -/

/-- The declared coordinates are the printed axis values times the axis
multipliers; the budgets are 25, 100 and 400 epochs. -/
theorem declared_coordinates :
    List.ofFn S3Cifar.budget = [25, 100, 400] ∧
    List.ofFn S3Cifar.learningRate =
      [(1 / 2) * (1 / 100), (1 / 4) * (1 / 100), (1 / 8) * (1 / 100), (1 / 16) * (1 / 100),
        (1 / 32) * (1 / 100), (1 / 64) * (1 / 100)] ∧
    List.ofFn S3Cifar.rawDecay =
      [(1 / 16) * (1 / 1000), (1 / 8) * (1 / 1000), (1 / 4) * (1 / 1000), (1 / 2) * (1 / 1000),
        1 * (1 / 1000)] ∧
    List.ofFn S3Cifar.normDecay = [1 / 80, 1 / 40, 1 / 20, 1 / 10, 1 / 5] := by
  decide +kernel

/-- The 100-epoch raw panel is the existing module, unchanged: its readings, its
observations and, for every cell selection, its meaning. -/
theorem raw100_reused :
    S3Cifar.rawReadings 1 = S3C100Raw.readings ∧
      S3Cifar.rawObservation 1 = S3C100Raw.observation ∧
      ∀ D : CellDomain, S3C100Raw.panelMeaning D = S3Cifar.rawMeaning 1 D :=
  ⟨rfl, rfl, fun _ => rfl⟩

/-- Every meaning retains the raw or normalized convention, AdamW, Top-1 percent,
the final value at the precise budget, the 26 2x64d network and the panel's
declared decay values. -/
theorem meanings_retained (t : Fin 3) (D : CellDomain) :
    (S3Cifar.rawMeaning t D).conventions = some [.rawDecay] ∧
    (S3Cifar.normMeaning t D).conventions = some [.normalizedDecay] ∧
    (S3Cifar.rawMeaning t D).method = .adamw ∧ (S3Cifar.normMeaning t D).method = .adamw ∧
    (S3Cifar.rawMeaning t D).metric = .top1 ∧ (S3Cifar.normMeaning t D).metric = .top1 ∧
    (S3Cifar.rawMeaning t D).unit = .percent ∧ (S3Cifar.normMeaning t D).unit = .percent ∧
    (S3Cifar.rawMeaning t D).plan.horizon = some (S3Cifar.budget t) ∧
    (S3Cifar.normMeaning t D).plan.horizon = some (S3Cifar.budget t) ∧
    (S3Cifar.rawMeaning t D).plan.endpointBudget = some (S3Cifar.budget t) ∧
    (S3Cifar.normMeaning t D).plan.endpointBudget = some (S3Cifar.budget t) ∧
    (S3Cifar.rawMeaning t D).plan.rule = some .finalEligible ∧
    (S3Cifar.normMeaning t D).plan.rule = some .finalEligible ∧
    (S3Cifar.rawMeaning t D).conditions.firstBlockWidth = some 64 ∧
    (S3Cifar.normMeaning t D).conditions.firstBlockWidth = some 64 ∧
    (S3Cifar.rawMeaning t D).conditions.depth = some 26 ∧
    (S3Cifar.normMeaning t D).conditions.depth = some 26 ∧
    (S3Cifar.rawMeaning t D).decays = .values (List.ofFn S3Cifar.rawDecay) ∧
    (S3Cifar.normMeaning t D).decays = .values (List.ofFn S3Cifar.normDecay) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl⟩

/-- The convention fields distinguish the raw and normalized meanings, even
when their other parameters have the same budget and domain. -/
theorem raw_norm_meanings_differ (t : Fin 3) (D : CellDomain) :
    (S3Cifar.rawMeaning t D).conventions ≠ (S3Cifar.normMeaning t D).conventions ∧
      S3Cifar.rawMeaning t D ≠ S3Cifar.normMeaning t D := by
  have hconvention :
      (S3Cifar.rawMeaning t D).conventions ≠
        (S3Cifar.normMeaning t D).conventions := by
    show (some [.rawDecay] : Option (List AdamW.ExperimentDesign.CoefficientConvention)) ≠
      some [.normalizedDecay]
    decide +kernel
  refine ⟨hconvention, ?_⟩
  intro h
  exact hconvention (congrArg MeasurementMeaning.conventions h)

/-- The recorded horizon distinguishes the 25- and 100-epoch raw meanings. -/
theorem budget_25_100_meanings_differ (D : CellDomain) :
    (S3Cifar.rawMeaning 0 D).plan.horizon ≠ (S3Cifar.rawMeaning 1 D).plan.horizon ∧
      S3Cifar.rawMeaning 0 D ≠ S3Cifar.rawMeaning 1 D := by
  have hbudget :
      (S3Cifar.rawMeaning 0 D).plan.horizon ≠
        (S3Cifar.rawMeaning 1 D).plan.horizon := by
    show (some (S3Cifar.budget 0) : Option ℚ) ≠ some (S3Cifar.budget 1)
    decide +kernel
  refine ⟨hbudget, ?_⟩
  intro h
  exact hbudget (congrArg (fun m : MeasurementMeaning => m.plan.horizon) h)

/-! ## Percentage bounds -/

/-- Every one of the 180 readings lies within 0 to 100 percent; censored ends are
the percentage bound 100. -/
theorem readings_percent :
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 5),
      0 ≤ (S3Cifar.rawReadings t a d).lower ∧ (S3Cifar.rawReadings t a d).upper ≤ 100) ∧
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 5),
      0 ≤ (S3Cifar.normReadings t a d).lower ∧ (S3Cifar.normReadings t a d).upper ≤ 100) := by
  decide +kernel

/-- Every table admitted by readings within 0 to 100 percent is a table of
percentages. -/
theorem admitted_percent {R : Fin 6 → Fin 5 → Reading}
    (hR : ∀ a d, 0 ≤ (R a d).lower ∧ (R a d).upper ≤ 100) {score : Fin 6 → Fin 5 → ℚ}
    (hadm : ∀ a d, (R a d).Admits (score a d)) :
    ∀ a d, 0 ≤ score a d ∧ score a d ≤ 100 := by
  intro a d
  obtain ⟨h0, h100⟩ := hR a d
  obtain ⟨hl, hu⟩ := hadm a d
  exact ⟨le_trans h0 hl, le_trans hu h100⟩

/-! ## Exact possible cells (learning-rate index, decay index) -/

theorem raw25_possible_cells :
    possibleMinimizers (S3Cifar.rawReadings 0) =
      {(1, 4), (2, 3), (2, 4), (3, 3), (3, 4), (4, 3)} := by
  decide +kernel

theorem raw100_possible_cells :
    possibleMinimizers (S3Cifar.rawReadings 1) = {(2, 2), (3, 2)} := by
  decide +kernel

theorem raw400_possible_cells :
    possibleMinimizers (S3Cifar.rawReadings 2) = {(1, 2), (2, 2), (3, 1)} := by
  decide +kernel

theorem norm25_possible_cells :
    possibleMinimizers (S3Cifar.normReadings 0) = {(2, 2)} := by
  decide +kernel

theorem norm100_possible_cells :
    possibleMinimizers (S3Cifar.normReadings 1) = {(2, 2), (3, 2), (3, 3)} := by
  decide +kernel

theorem norm400_possible_cells :
    possibleMinimizers (S3Cifar.normReadings 2) = {(3, 2), (3, 3), (4, 2)} := by
  decide +kernel

/-! ## Printed circle flags -/

/-- Each of the six panels has ten marked cells. This counts only the printed
flags, without assigning them a ranking interpretation. -/
theorem circled_cell_counts :
    (∀ t : Fin 3,
      ((Finset.univ : Finset (Fin 6 × Fin 5)).filter
        (fun c => S3Cifar.rawCircled t c.1 c.2 = true)).card = 10) ∧
    (∀ t : Fin 3,
      ((Finset.univ : Finset (Fin 6 × Fin 5)).filter
        (fun c => S3Cifar.normCircled t c.1 c.2 = true)).card = 10) := by
  decide +kernel

/-- All possible minimizers from the admitted intervals have printed markers.
The implication retains ties. It neither identifies the historical minimizing
cell among marked cells nor ranks the marked cells against each other. -/
theorem possible_minimizers_circled :
    (∀ t : Fin 3, ∀ c : Fin 6 × Fin 5,
      c ∈ possibleMinimizers (S3Cifar.rawReadings t) →
        S3Cifar.rawCircled t c.1 c.2 = true) ∧
    (∀ t : Fin 3, ∀ c : Fin 6 × Fin 5,
      c ∈ possibleMinimizers (S3Cifar.normReadings t) →
        S3Cifar.normCircled t c.1 c.2 = true) := by
  decide +kernel

/-! ## The bounded witness of the 100-to-400 raw non-entailment -/

/-- Both witness tables are admitted, are tables of percentages, and retain a global
minimizer at decay index 2, raw decay 1/4000. -/
theorem raw_100_400_witness :
    (∀ a d, (S3Cifar.rawReadings 1 a d).Admits
      (favoringCell (S3Cifar.rawReadings 1) (3, 2) a d)) ∧
    (∀ a d, (S3Cifar.rawReadings 2 a d).Admits
      (favoringCell (S3Cifar.rawReadings 2) (2, 2) a d)) ∧
    (∀ a d, 0 ≤ favoringCell (S3Cifar.rawReadings 1) (3, 2) a d ∧
      favoringCell (S3Cifar.rawReadings 1) (3, 2) a d ≤ 100) ∧
    (∀ a d, 0 ≤ favoringCell (S3Cifar.rawReadings 2) (2, 2) a d ∧
      favoringCell (S3Cifar.rawReadings 2) (2, 2) a d ≤ 100) ∧
    ((3, 2) : Fin 6 × Fin 5) ∈ minimizers Finset.univ
      (fun c : Fin 6 × Fin 5 => favoringCell (S3Cifar.rawReadings 1) (3, 2) c.1 c.2) ∧
    ((2, 2) : Fin 6 × Fin 5) ∈ minimizers Finset.univ
      (fun c : Fin 6 × Fin 5 => favoringCell (S3Cifar.rawReadings 2) (2, 2) c.1 c.2) ∧
    S3Cifar.rawDecay 2 = 1 / 4000 := by
  refine ⟨admitted_favoringCell (S3Cifar.rawReadings 1) (3, 2),
    admitted_favoringCell (S3Cifar.rawReadings 2) (2, 2),
    admitted_percent (readings_percent.1 1) (admitted_favoringCell (S3Cifar.rawReadings 1) (3, 2)),
    admitted_percent (readings_percent.1 2) (admitted_favoringCell (S3Cifar.rawReadings 2) (2, 2)),
    mem_minimizers_favoringCell (S3Cifar.rawReadings 1) raw100_possible_32,
    mem_minimizers_favoringCell (S3Cifar.rawReadings 2) raw400_possible_22, ?_⟩
  decide +kernel

/-- Coordinates of the witness cells used by the normalized non-determination
theorems. -/
theorem witness_coordinates :
    S3Cifar.learningRate 2 = 1 / 800 ∧ S3Cifar.learningRate 3 = 1 / 1600 ∧
      S3Cifar.learningRate 4 = 1 / 3200 ∧ S3Cifar.normDecay 2 = 1 / 20 ∧
      S3Cifar.normDecay 3 = 1 / 10 ∧ S3Cifar.rawDecay 2 = 1 / 4000 := by
  decide +kernel

end AdamW.ReportedNormalizationCifarChecks
