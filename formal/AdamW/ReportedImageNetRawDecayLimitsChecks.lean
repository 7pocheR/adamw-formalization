import AdamW.ReportedImageNetRawDecayLimits

/-!
Checks of the source-specific raw-decay limitation. Numerical completions
here witness compatibility with reported intervals, not historical executions.
The explicit endpoint-horizon specialization below is an arithmetic model
choice, not a recovered historical protocol.
-/

noncomputable section

namespace AdamW.ReportedImageNetRawDecayLimitsChecks

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedNormalizationTransfer
open AdamW.ReportedImageNetRawDecayLimits

/-- Source and target endpoints have no common epoch count in the supplied
panels. Corresponding column indices cannot justify equal-budget comparisons. -/
theorem budgets_are_distinct :
    List.ofFn S3Cifar.budget = [25, 100, 400] ∧
    List.ofFn S3ImageNet.budget = [1, 16, 64] ∧
    ∀ t u : Fin 3, S3Cifar.budget t ≠ S3ImageNet.budget u := by
  decide +kernel

/-- The final endpoint uses the existing AdamW Top-5 percentage observations,
network and rate axis; it does not silently fill the undeclared horizon. -/
theorem meaning_retained (u : Fin 3) (a : Fin 6) (d : Fin 7) :
    (S3ImageNet.adamwObservation u a d).meaning.metric = .top5 ∧
    (S3ImageNet.adamwObservation u a d).meaning.unit = .percent ∧
    (S3ImageNet.adamwObservation u a d).meaning.method = .adamw ∧
    (S3ImageNet.adamwObservation u a d).meaning.conventions = some [.normalizedDecay] ∧
    (S3ImageNet.adamwObservation u a d).meaning.conditions.batchSize = some 128 ∧
    (S3ImageNet.adamwObservation u a d).meaning.conditions.firstBlockWidth = some 64 ∧
    (S3ImageNet.adamwObservation u a d).meaning.plan.endpointBudget =
      some (S3ImageNet.budget u) ∧
    (S3ImageNet.adamwObservation u a d).meaning.plan.horizon = none :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- All nine normalized tables have numerical inhabitants. This does not
assert that the endpoint tables arise from designated historical runs. -/
theorem normalized_constraints_consistent :
    (∀ (t : Fin 3) (a : Fin 6) (d : Fin 5),
      (S3Cifar.normReadings t a d).Admits (S3Cifar.normReadings t a d).lower) ∧
    (∀ (u : Fin 3) (a : Fin 6) (d : Fin 7),
      (S3ImageNet.adamwReadings u a d).Admits (S3ImageNet.adamwReadings u a d).lower) ∧
    (∀ (u : Fin 3) (a : Fin 6) (d : Fin 7),
      (S3ImageNet.sgdwReadings u a d).Admits (S3ImageNet.sgdwReadings u a d).lower) :=
  ⟨fun t a d => ⟨le_rfl, (S3Cifar.normReadings t a d).lower_le_upper⟩,
    fun u a d => ⟨le_rfl, (S3ImageNet.adamwReadings u a d).lower_le_upper⟩,
    fun u a d => ⟨le_rfl, (S3ImageNet.sgdwReadings u a d).lower_le_upper⟩⟩

/-- Both actual transfer columns have nonempty admitted alternatives at all
three target endpoints, without modifying any normalized entry. -/
theorem both_transferred_columns_have_limits (B : ℝ) (T : Fin 3 → ℝ)
    (hB : 0 < B) (hT : ∀ u, 0 < T u) :
    RawDecayLimits (fun u a d => (S3ImageNet.adamwReadings u a d).lower) 4 128 B T ∧
    RawDecayLimits (fun u a d => (S3ImageNet.adamwReadings u a d).lower) 5 128 B T :=
  ⟨raw_decay_limits_of_admitted _ normalized_constraints_consistent.2.1
      4 (Or.inl rfl) 128 B T (by norm_num) hB hT,
    raw_decay_limits_of_admitted _ normalized_constraints_consistent.2.1
      5 (Or.inr rfl) 128 B T (by norm_num) hB hT⟩

/-- Optional common-horizon arithmetic at 1/16/64 epochs. It does not identify
these horizons with historical run horizons, which the meanings leave open. -/
theorem endpoint_horizon_specialization (B : ℝ) (hB : 0 < B) :
    RawDecayLimits (fun u a d => (S3ImageNet.adamwReadings u a d).lower)
      4 128 B (fun u => (S3ImageNet.budget u : ℝ)) ∧
    RawDecayLimits (fun u a d => (S3ImageNet.adamwReadings u a d).lower)
      5 128 B (fun u => (S3ImageNet.budget u : ℝ)) := by
  apply both_transferred_columns_have_limits B _ hB
  intro u
  have h : (0 : ℚ) < S3ImageNet.budget u := by fin_cases u <;> decide +kernel
  have casted : ((0 : ℚ) : ℝ) < (S3ImageNet.budget u : ℝ) := Rat.cast_lt.mpr h
  simpa only [Rat.cast_zero] using casted

/-- Same raw coefficient is distinct from same normalized coefficient for the
positive transferred values and the adopted size ratio. -/
theorem raw_and_normalized_coordinates_differ (j : Fin 7) (hj : j = 4 ∨ j = 5)
    (b B T : ℝ) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    ∀ d : Fin 7, coefficient (S3ImageNet.decay j) b B T none ≠
      coefficient (S3ImageNet.decay j) b B T (some d) := fun d =>
  ne_of_gt ((same_raw_coefficient_properties j hj b B T hb hB hT).2.2 d)

/-- Zero decay is different: source and target raw coefficients coincide.
The positive transferred-coefficient hypotheses must not be removed. -/
theorem zero_coefficient_coincides (b B T : ℝ) :
    coefficient 0 b B T none = coefficient 0 b B T (some 0) := by
  norm_num [coefficient, normalizedDecay, S3ImageNet.decay]

/-- The percentage convention cannot be replaced by the fraction interval
[0,1]; an actually supplied normalized entry already exceeds 1. -/
theorem percentage_is_not_fraction (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d)) :
    1 < score 2 2 4 :=
  lt_of_lt_of_le (by decide +kernel : (1 : ℚ) < (S3ImageNet.adamwReadings 2 2 4).lower)
    (ha 2 2 4).1

theorem negative_raw_error_rejected (score : Fin 3 → Fin 6 → Fin 7 → ℚ) :
    ¬ ExtendsNormalized score (withRawValues score (fun _ => -1)) := by
  intro h
  have hbad := (h.2 0 0 none).1
  change (0 : ℚ) ≤ -1 at hbad
  norm_num at hbad

theorem raw_error_above_100_rejected (score : Fin 3 → Fin 6 → Fin 7 → ℚ) :
    ¬ ExtendsNormalized score (withRawValues score (fun _ => 101)) := by
  intro h
  have hbad := (h.2 0 0 none).2
  change (101 : ℚ) ≤ 100 at hbad
  norm_num at hbad

/-- Changing one supplied normalized value is rejected, independently of
which raw values the numerical completion assigns. -/
theorem normalized_entry_change_rejected (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (extended : ExtendedTable) (u : Fin 3) (a : Fin 6) (d : Fin 7)
    (hchange : extended u a (some d) ≠ score u a d) :
    ¬ ExtendsNormalized score extended := fun h => hchange (h.1 u a d)

/-- The lower and higher completions preserve exactly the SAME table, so
the result does not depend on changing a graph reading within its interval. -/
theorem alternatives_agree_on_all_normalized_entries
    (score : Fin 3 → Fin 6 → Fin 7 → ℚ) (first second : ExtendedTable)
    (hfirst : ExtendsNormalized score first) (hsecond : ExtendsNormalized score second) :
    ∀ u a d, first u a (some d) = second u a (some d) := fun u a d =>
  (hfirst.1 u a d).trans (hsecond.1 u a d).symm

#print axioms same_raw_coefficient_properties
#print axioms normalized_column_interior
#print axioms three_raw_completions
#print axioms raw_order_not_determined
#print axioms fixed_rate_raw_order_not_determined
#print axioms raw_decay_limits_of_admitted
#print axioms source_minimizer_index
#print axioms reported_imagenet_raw_decay_limits
#print axioms normalized_constraints_consistent
#print axioms both_transferred_columns_have_limits
#print axioms endpoint_horizon_specialization
#print axioms negative_raw_error_rejected
#print axioms raw_error_above_100_rejected
#print axioms normalized_entry_change_rejected

end AdamW.ReportedImageNetRawDecayLimitsChecks
