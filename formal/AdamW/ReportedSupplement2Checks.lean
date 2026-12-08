import AdamW.ReportedSupplement2
import AdamW.ReportedSurface

/-!
Focused checks of the Appendix D comparison (`ReportedSupplement2`):

* the declared coordinates are the printed axis values times the axis
  multipliers (1 for both S2 axes, 0.01 and 0.001 for the S3 axes);
* the declared epoch horizons are 1800 and 100, and 1800 = 18 * 100. This is a
  ratio of declared epoch budgets, not of runtime, wall-clock time or compute;
* the S2 meaning is not `surface100` for any parameters, and the S3 meaning
  admits the raw decoupled convention only;
* the three derived intervals are sharp: both ends of each are attained by
  admitted tables;
* the readings bound the S2 grid minimum but do not determine the minimizing
  node;
* non-entailment for untested settings: one hypothetical configuration outside
  the declared S2 grid, with every retained cell unchanged, reverses the
  comparison of the minima for every admitted pair of tables.

Admitted tables are candidates for the exact quantities, and the extension is an
abstract admissible extension of the supplied measurements. Neither is asserted
to be realized by a historical execution, and the declared grids are not changed.
-/

namespace AdamW.ReportedSupplement2Checks

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedSupplement2

/-! ## Declared coordinates, budgets and conventions -/

/-- The declared coordinates are the printed axis values times the axis
multipliers. -/
theorem declared_coordinates :
    List.ofFn S2Adam1800.learningRate = [1 / 100, 1 / 1000, 1 / 10000, 1 / 100000] ∧
    List.ofFn S2Adam1800.decay = [1 / 1000000, 1 / 100000, 1 / 10000, 1 / 1000] ∧
    List.ofFn S3C100Raw.learningRate =
      [(1 / 2) * (1 / 100), (1 / 4) * (1 / 100), (1 / 8) * (1 / 100), (1 / 16) * (1 / 100),
        (1 / 32) * (1 / 100), (1 / 64) * (1 / 100)] ∧
    List.ofFn S3C100Raw.decay =
      [(1 / 16) * (1 / 1000), (1 / 8) * (1 / 1000), (1 / 4) * (1 / 1000), (1 / 2) * (1 / 1000),
        1 * (1 / 1000)] := by
  decide +kernel

/-- The declared epoch horizons of the two compared meanings are 1800 and 100, and
1800 = 18 * 100: the printed "18 times less epochs" (TeX line 982) is this ratio of
declared epoch budgets. It is not a runtime, wall-clock or compute ratio. -/
theorem declared_epoch_ratio (D E : CellDomain) :
    ∃ e2 e3 : ℚ, (S2Adam1800.panelMeaning D).plan.horizon = some e2 ∧
      (S3C100Raw.panelMeaning E).plan.horizon = some e3 ∧ e2 = 18 * e3 :=
  ⟨1800, 100, rfl, rfl, by norm_num⟩

/-- The S2 meaning is not `surface100` for any method, conventions, coordinates,
schedule or cells: its declared horizon is 1800 epochs, not 100. -/
theorem s2_not_surface100 (method : AdamW.ExperimentDesign.Method)
    (conventions : Option (List AdamW.ExperimentDesign.CoefficientConvention))
    (rates decays : List ℚ) (schedule : SchedulePattern) (D E : CellDomain) :
    S2Adam1800.panelMeaning D ≠ Paper.surface100 method conventions rates decays schedule E := by
  intro h
  have hh : (some 1800 : Option ℚ) = some 100 :=
    congrArg (fun μ : MeasurementMeaning => μ.plan.horizon) h
  exact absurd (Option.some.inj hh) (by norm_num)

/-- The S3 meaning admits the raw decoupled convention only, not both decoupled
conventions as the Figure 1 and Figure 2 AdamW meanings do. -/
theorem s3_raw_only (E : CellDomain) :
    (S3C100Raw.panelMeaning E).conventions = some [.rawDecay] ∧
      (S3C100Raw.panelMeaning E).conventions ≠ Paper.decoupled := by
  refine ⟨rfl, fun h => ?_⟩
  have h' : ([.rawDecay] : List AdamW.ExperimentDesign.CoefficientConvention) =
      [.rawDecay, .normalizedDecay] := Option.some.inj h
  exact absurd (congrArg List.length h') (by decide)

/-! ## Sharpness of the derived intervals -/

/-- The minimum over all cells of a complete table equals `v` when the cell
`(a₀, d₀)` has the value `v` and no cell is below `v`. The proof is generic: it is
stated for an abstract table, so applying it to a concrete reading table needs no
unfolding of that table, only the supplied witness and floor facts. -/
private theorem table_minimum_eq {m n : ℕ} (f : Fin m → Fin n → ℚ)
    (h : (Finset.univ : Finset (Fin m × Fin n)).Nonempty) (a₀ : Fin m) (d₀ : Fin n) {v : ℚ}
    (hv : f a₀ d₀ = v) (hall : ∀ a d, v ≤ f a d) :
    minimum Finset.univ (fun c : Fin m × Fin n => f c.1 c.2) h = v := by
  apply le_antisymm
  · have hm : minimum Finset.univ (fun c : Fin m × Fin n => f c.1 c.2) h ≤ f a₀ d₀ :=
      minimum_le Finset.univ (fun c : Fin m × Fin n => f c.1 c.2) h (Finset.mem_univ (a₀, d₀))
    rw [hv] at hm
    exact hm
  · exact le_minimum_of_bound Finset.univ (fun c : Fin m × Fin n => f c.1 c.2) h
      (fun c _ => hall c.1 c.2)

/-- The tables of S2 lower and upper endpoints are admitted and attain the two ends
of `[141/32, 9/2]`. -/
theorem s2_bounds_sharp :
    (∀ a d, (S2Adam1800.readings a d).Admits (S2Adam1800.readings a d).lower) ∧
    (∀ a d, (S2Adam1800.readings a d).Admits (S2Adam1800.readings a d).upper) ∧
    minimum Finset.univ (fun c : Fin 4 × Fin 4 => (S2Adam1800.readings c.1 c.2).lower)
      s2Cells_nonempty = 141 / 32 ∧
    minimum Finset.univ (fun c : Fin 4 × Fin 4 => (S2Adam1800.readings c.1 c.2).upper)
      s2Cells_nonempty = 9 / 2 := by
  have hlo : ∀ a d, (S2Adam1800.readings a d).Admits (S2Adam1800.readings a d).lower := by
    intro a d
    exact ⟨le_rfl, (S2Adam1800.readings a d).lower_le_upper⟩
  have hup : ∀ a d, (S2Adam1800.readings a d).Admits (S2Adam1800.readings a d).upper := by
    intro a d
    exact ⟨(S2Adam1800.readings a d).lower_le_upper, le_rfl⟩
  exact ⟨hlo, hup,
    table_minimum_eq (fun a d => (S2Adam1800.readings a d).lower) s2Cells_nonempty 2 2
      s2_witness.2.2.1 s2_lower_floor,
    table_minimum_eq (fun a d => (S2Adam1800.readings a d).upper) s2Cells_nonempty 2 2
      s2_witness.2.2.2 s2_upper_floor⟩

/-- The tables of S3 lower and upper endpoints are admitted and attain the two ends
of `[61/16, 63/16]`. -/
theorem s3_bounds_sharp :
    (∀ a d, (S3C100Raw.readings a d).Admits (S3C100Raw.readings a d).lower) ∧
    (∀ a d, (S3C100Raw.readings a d).Admits (S3C100Raw.readings a d).upper) ∧
    minimum Finset.univ (fun c : Fin 6 × Fin 5 => (S3C100Raw.readings c.1 c.2).lower)
      s3Cells_nonempty = 61 / 16 ∧
    minimum Finset.univ (fun c : Fin 6 × Fin 5 => (S3C100Raw.readings c.1 c.2).upper)
      s3Cells_nonempty = 63 / 16 := by
  have hlo : ∀ a d, (S3C100Raw.readings a d).Admits (S3C100Raw.readings a d).lower := by
    intro a d
    exact ⟨le_rfl, (S3C100Raw.readings a d).lower_le_upper⟩
  have hup : ∀ a d, (S3C100Raw.readings a d).Admits (S3C100Raw.readings a d).upper := by
    intro a d
    exact ⟨(S3C100Raw.readings a d).lower_le_upper, le_rfl⟩
  exact ⟨hlo, hup,
    table_minimum_eq (fun a d => (S3C100Raw.readings a d).lower) s3Cells_nonempty 3 2
      s3_witness.2.2.1 s3_lower_floor,
    table_minimum_eq (fun a d => (S3C100Raw.readings a d).upper) s3Cells_nonempty 3 2
      s3_witness.2.2.2 s3_upper_floor⟩

/-- Both ends of `[15/32, 11/16]` are attained by admitted pairs: S2 lower endpoints
with S3 upper endpoints give 15/32, S2 upper endpoints with S3 lower endpoints give
11/16. -/
theorem difference_bounds_sharp :
    minimum Finset.univ (fun c : Fin 4 × Fin 4 => (S2Adam1800.readings c.1 c.2).lower)
        s2Cells_nonempty -
      minimum Finset.univ (fun c : Fin 6 × Fin 5 => (S3C100Raw.readings c.1 c.2).upper)
        s3Cells_nonempty = 15 / 32 ∧
    minimum Finset.univ (fun c : Fin 4 × Fin 4 => (S2Adam1800.readings c.1 c.2).upper)
        s2Cells_nonempty -
      minimum Finset.univ (fun c : Fin 6 × Fin 5 => (S3C100Raw.readings c.1 c.2).lower)
        s3Cells_nonempty = 11 / 16 := by
  obtain ⟨-, -, l2, u2⟩ := s2_bounds_sharp
  obtain ⟨-, -, l3, u3⟩ := s3_bounds_sharp
  constructor
  · rw [l2, u3]
    norm_num
  · rw [u2, l3]
    norm_num

/-! ## The minimizing S2 node is not determined -/

/-- Two admitted S2 tables with different unique minimizers: the table of lower
endpoints is minimized only at learning rate 1e-4 and L2 factor 1e-4 (indices 2,
2), and the existing table favoring decay index 0 (lower endpoint at L2 factor
1e-6 in every row, upper endpoints elsewhere) only at learning rate 1e-3 and L2
factor 1e-6 (indices 1, 0). The readings bound the minimum value without
determining where it is attained. -/
theorem s2_minimizer_undetermined :
    ReportedSurface.Admitted S2Adam1800.readings (fun a d => (S2Adam1800.readings a d).lower) ∧
    ReportedSurface.Admitted S2Adam1800.readings (ReportedSurface.favoring S2Adam1800.readings 0) ∧
    minimizers Finset.univ (fun c : Fin 4 × Fin 4 => (S2Adam1800.readings c.1 c.2).lower) =
      {(2, 2)} ∧
    minimizers Finset.univ
        (fun c : Fin 4 × Fin 4 => ReportedSurface.favoring S2Adam1800.readings 0 c.1 c.2) =
      {(1, 0)} := by
  refine ⟨?_, ReportedSurface.admitted_favoring S2Adam1800.readings 0, ?_, ?_⟩
  · intro a d
    exact ⟨le_rfl, (S2Adam1800.readings a d).lower_le_upper⟩
  · decide +kernel
  · decide +kernel

/-! ## Non-entailment for untested settings -/

/-- The S2 table extended by one hypothetical configuration outside the declared
4 x 4 grid, the index `none`, with value `v`. The index `some c` is the retained
declared cell `c` with its value unchanged. The added configuration has no reading
and no designated run: this is an abstract admissible extension of the supplied
measurements, not a historical execution, and the declared grid is unchanged. -/
def extendS2 (score : Fin 4 → Fin 4 → ℚ) (v : ℚ) : Option (Fin 4 × Fin 4) → ℚ
  | some c => score c.1 c.2
  | none => v

theorem extendedCells_nonempty : (Finset.univ : Finset (Option (Fin 4 × Fin 4))).Nonempty :=
  ⟨none, Finset.mem_univ _⟩

/-- For every pair of tables admitted by the 46 readings, the S3 grid minimum is
below the S2 grid minimum; yet one added S2 configuration with any value below
61/16, every retained cell unchanged, puts the minimum of the extended S2 grid
below the S3 grid minimum. The declared grids therefore do not determine the
comparison of the best values over untested settings. -/
theorem unobserved_configuration_reverses (s2 : Fin 4 → Fin 4 → ℚ) (s3 : Fin 6 → Fin 5 → ℚ)
    (h2 : ∀ a d, (S2Adam1800.readings a d).Admits (s2 a d))
    (h3 : ∀ a d, (S3C100Raw.readings a d).Admits (s3 a d)) {v : ℚ} (hv : v < 61 / 16) :
    (∀ c : Fin 4 × Fin 4, extendS2 s2 v (some c) = s2 c.1 c.2) ∧
    minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty <
      minimum Finset.univ (fun c : Fin 4 × Fin 4 => s2 c.1 c.2) s2Cells_nonempty ∧
    minimum Finset.univ (extendS2 s2 v) extendedCells_nonempty <
      minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty := by
  obtain ⟨l2, -⟩ := s2_minimum_bounds s2 h2
  obtain ⟨l3, u3⟩ := s3_minimum_bounds s3 h3
  have hext : minimum Finset.univ (extendS2 s2 v) extendedCells_nonempty ≤ v :=
    minimum_le Finset.univ (extendS2 s2 v) extendedCells_nonempty (Finset.mem_univ none)
  exact ⟨fun _ => rfl, by linarith, by linarith⟩

/-- Non-entailment within the percentage domain: the readings do not entail that
the S3 grid minimum is at most the minimum of every extension of the S2 grid by one
configuration whose added value is a percentage, `0 ≤ v ≤ 100`. The witness is the
pair of lower-endpoint tables (all retained cells unchanged) with the added value
15/4 percent, inside the plotted colour range 3 to 5 of both panels. -/
theorem grid_optimum_not_entailed_for_untested :
    ¬ ∀ (s2 : Fin 4 → Fin 4 → ℚ) (s3 : Fin 6 → Fin 5 → ℚ) (v : ℚ),
      (∀ a d, (S2Adam1800.readings a d).Admits (s2 a d)) →
      (∀ a d, (S3C100Raw.readings a d).Admits (s3 a d)) →
      0 ≤ v → v ≤ 100 →
      minimum Finset.univ (fun c : Fin 6 × Fin 5 => s3 c.1 c.2) s3Cells_nonempty ≤
        minimum Finset.univ (extendS2 s2 v) extendedCells_nonempty := by
  intro h
  obtain ⟨hlo2, -, -, -⟩ := s2_bounds_sharp
  obtain ⟨hlo3, -, -, -⟩ := s3_bounds_sharp
  have hge := h (fun a d => (S2Adam1800.readings a d).lower)
    (fun a d => (S3C100Raw.readings a d).lower) (15 / 4) hlo2 hlo3 (by norm_num) (by norm_num)
  have hrev := (unobserved_configuration_reverses (fun a d => (S2Adam1800.readings a d).lower)
    (fun a d => (S3C100Raw.readings a d).lower) hlo2 hlo3 (v := 15 / 4) (by norm_num)).2.2
  exact absurd hge (not_le.mpr hrev)

end AdamW.ReportedSupplement2Checks
