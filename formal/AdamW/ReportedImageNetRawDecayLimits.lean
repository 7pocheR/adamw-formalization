import AdamW.ReportedNormalizationTransfer
import AdamW.NormalizationDatasetScale
import Mathlib.Data.Rat.Cast.Order

/-!
# The unreported ImageNet32x32 raw-decay comparison

The primary TeX line 991 predicts worse performance from retaining the CIFAR
raw coefficient at a common epoch budget. The six ImageNet panels at lines
1023--1029 contain normalized AdamW and SGDW only. Their endpoint budgets are
1, 16 and 64; the CIFAR endpoints are 25, 100 and 400.

This module preserves the existing nine normalized tables and their transfer
findings. At each ImageNet endpoint it appends an unreported AdamW column at
the same six learning rates. Its values have only the rational percentage
domain [0,100]. The raw coefficient is the source prescribed coefficient at
the SAME positive batch size and normalization horizon, with the adopted
24-fold training-count ratio. For either possible source-minimizing normalized
coefficient, this raw coefficient is strictly beyond every plotted coefficient.

Every admitted normalized table permits lower, equal and higher raw column
minima, keeping every normalized entry fixed. The comparisons use the existing
finite minimum over the target learning rates, as does the existing transfer
excess. There is no invented criterion for "much worse". The numerical
completions are not asserted to be realizable by a historical computation.

The normalization horizons remain explicit parameters. They are shared across
the source and target coefficient formulas, not identified with matching
CIFAR/ImageNet column indices or with an undeclared historical run horizon.
Historical measurement associations remain those of the imported observations;
no observations are attributed to the modern implementation.
-/

noncomputable section

namespace AdamW.ReportedImageNetRawDecayLimits

open AdamW.Execution AdamW.Execution.Paper.Surfaces
open AdamW.ExperimentComparisons AdamW.ReportedNormalizationTransfer

/-- `some d` retains the normalized node; `none` is the additional, unreported
raw coefficient. All three endpoints and all six AdamW learning rates remain. -/
abbrev ExtendedTable := Fin 3 → Fin 6 → Option (Fin 7) → ℚ

/-- Equality at EVERY supplied normalized node, and the Top-5 percentage
domain at every node, including the unreported raw column. -/
def ExtendsNormalized (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (extended : ExtendedTable) : Prop :=
  (∀ u a d, extended u a (some d) = score u a d) ∧
    (∀ u a k, 0 ≤ extended u a k ∧ extended u a k ≤ 100)

/-- The fixed coordinate map shared by all numerical completions. `none`
means the SAME raw coefficient prescribed on the source dataset at `T`;
`some d` means the normalized target coefficient at that same `T`.
Neither a learning-rate multiplier nor a new normalization is applied to
the raw coefficient. The separate schedule multiplier is not modeled here. -/
def coefficient (sourceNormalized : ℚ) (b B T : ℝ) : Option (Fin 7) → ℝ
  | none => normalizedDecay (sourceNormalized : ℝ) b B T
  | some d => normalizedDecay (S3ImageNet.decay d : ℝ) b (B * 24) T

/-- The existing minimum over the six ImageNet AdamW learning rates at one
normalized coefficient. This is test-error selection, not a training-only rule. -/
abbrev normalizedColumnMinimum (score : Fin 6 → Fin 7 → ℚ) (j : Fin 7) : ℚ :=
  minimum Finset.univ (fun a : Fin 6 => score a j) targetRates_nonempty

/-- The same selection over the same rates, on the additional raw column. -/
abbrev rawColumnMinimum (extended : ExtendedTable) (u : Fin 3) : ℚ :=
  minimum Finset.univ (fun a : Fin 6 => extended u a none) targetRates_nonempty

/-- Finite facts about the ACTUAL normalized ImageNet readings, not an extra
empirical hypothesis. Values above a colour scale still retain upper bound 100. -/
theorem adamw_reading_domain :
    ∀ (u : Fin 3) (a : Fin 6) (d : Fin 7),
      0 < (S3ImageNet.adamwReadings u a d).lower ∧
        (S3ImageNet.adamwReadings u a d).upper ≤ 100 := by
  decide +kernel

theorem transferred_axis_bounds (j : Fin 7) (hj : j = 4 ∨ j = 5) :
    (1 / 20 : ℚ) ≤ S3ImageNet.decay j ∧
      ∀ d : Fin 7, S3ImageNet.decay d ≤ 1 / 5 := by
  rcases hj with rfl | rfl <;> decide +kernel

/-- For BOTH transferred source values, the same raw coefficient is not a
plotted ImageNet coefficient. Its normalized target coordinate is the source
normalized value times sqrt(24), not that value and not five times that value. -/
theorem same_raw_coefficient_properties (j : Fin 7) (hj : j = 4 ∨ j = 5)
    (b B T : ℝ) (hb : 0 < b) (hB : 0 < B) (hT : 0 < T) :
    coefficient (S3ImageNet.decay j) b B T none /
        coefficient (S3ImageNet.decay j) b B T (some j) = Real.sqrt 24 ∧
    normalizedDecay ((S3ImageNet.decay j : ℝ) * Real.sqrt 24) b (B * 24) T =
        coefficient (S3ImageNet.decay j) b B T none ∧
    ∀ d : Fin 7, coefficient (S3ImageNet.decay j) b B T (some d) <
      coefficient (S3ImageNet.decay j) b B T none := by
  have hv : (1 / 20 : ℝ) ≤ (S3ImageNet.decay j : ℝ) := by
    calc
      (1 / 20 : ℝ) = ((1 / 20 : ℚ) : ℝ) := by norm_num
      _ ≤ (S3ImageNet.decay j : ℝ) :=
        Rat.cast_le.mpr (transferred_axis_bounds j hj).1
  have hvpos : 0 < (S3ImageNet.decay j : ℝ) := lt_of_lt_of_le (by norm_num) hv
  have hroot : Real.sqrt (24 : ℝ) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have heq : normalizedDecay ((S3ImageNet.decay j : ℝ) * Real.sqrt 24)
      b (B * 24) T = normalizedDecay (S3ImageNet.decay j : ℝ) b B T := by
    calc
      normalizedDecay ((S3ImageNet.decay j : ℝ) * Real.sqrt 24) b (B * 24) T =
          normalizedDecay (S3ImageNet.decay j : ℝ) b (B * 24) T * Real.sqrt 24 := by
            unfold normalizedDecay
            ring
      _ = normalizedDecay (S3ImageNet.decay j : ℝ) b B T := by
        rw [NormalizationDatasetScale.dataset_scale_24 _ _ _ _ hb hB hT]
        exact div_mul_cancel₀ _ hroot
  refine ⟨NormalizationDatasetScale.source_over_scaled_24 _ _ _ _
    (ne_of_gt hvpos) hb hB hT, heq, ?_⟩
  intro d
  have hd : (S3ImageNet.decay d : ℝ) ≤ 1 / 5 := by
    calc
      (S3ImageNet.decay d : ℝ) ≤ ((1 / 5 : ℚ) : ℝ) :=
        Rat.cast_le.mpr ((transferred_axis_bounds j hj).2 d)
      _ = (1 / 5 : ℝ) := by norm_num
  have hfour : (4 : ℝ) < Real.sqrt 24 :=
    lt_trans (by norm_num) NormalizationDatasetScale.sqrt_24_bounds.1
  have hlt : (S3ImageNet.decay d : ℝ) <
      (S3ImageNet.decay j : ℝ) * Real.sqrt 24 := by
    calc
      (S3ImageNet.decay d : ℝ) ≤ 1 / 5 := hd
      _ = (1 / 20 : ℝ) * 4 := by norm_num
      _ < (1 / 20 : ℝ) * Real.sqrt 24 :=
        mul_lt_mul_of_pos_left hfour (by norm_num)
      _ ≤ (S3ImageNet.decay j : ℝ) * Real.sqrt 24 :=
        mul_le_mul_of_nonneg_right hv (Real.sqrt_nonneg _)
  have hfactor : 0 < Real.sqrt (b / ((B * 24) * T)) :=
    Real.sqrt_pos.mpr (div_pos hb (mul_pos (mul_pos hB (by norm_num)) hT))
  change normalizedDecay (S3ImageNet.decay d : ℝ) b (B * 24) T <
    normalizedDecay (S3ImageNet.decay j : ℝ) b B T
  rw [← heq]
  exact mul_lt_mul_of_pos_right hlt hfactor

/-- At each endpoint the normalized column minimum for either transferred
coefficient lies STRICTLY inside the percentage domain. The lower bound uses
every entry and attainment; rate index 1 supplies a nonsaturated upper bound. -/
theorem normalized_column_interior (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (j : Fin 7) (hj : j = 4 ∨ j = 5) (u : Fin 3) :
    0 < normalizedColumnMinimum (score u) j ∧
      normalizedColumnMinimum (score u) j < 100 := by
  obtain ⟨a, -, heq⟩ := minimum_attained Finset.univ
    (fun a : Fin 6 => score u a j) targetRates_nonempty
  have hpos : 0 < score u a j :=
    lt_of_lt_of_le (adamw_reading_domain u a j).1 (ha u a j).1
  have hupper : (S3ImageNet.adamwReadings u 1 j).upper < 100 := by
    rcases hj with rfl | rfl <;> fin_cases u <;> decide +kernel
  have hmin : normalizedColumnMinimum (score u) j ≤ score u 1 j :=
    minimum_le _ _ _ (Finset.mem_univ (1 : Fin 6))
  exact ⟨by simpa only [heq] using hpos,
    lt_of_le_of_lt (hmin.trans (ha u 1 j).2) hupper⟩

/-- A numerical completion with a constant raw column at each endpoint.
It is used only as a witness of consistency with reported constraints. -/
def withRawValues (score : Fin 3 → Fin 6 → Fin 7 → ℚ) (raw : Fin 3 → ℚ) :
    ExtendedTable := fun u a k => match k with
  | none => raw u
  | some d => score u a d

theorem withRawValues_extends (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (raw : Fin 3 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (hr : ∀ u, 0 ≤ raw u ∧ raw u ≤ 100) :
    ExtendsNormalized score (withRawValues score raw) := by
  refine ⟨fun _ _ _ => rfl, ?_⟩
  intro u a k
  cases k with
  | none => exact hr u
  | some d =>
      exact ⟨(le_of_lt (adamw_reading_domain u a d).1).trans (ha u a d).1,
        (ha u a d).2.trans (adamw_reading_domain u a d).2⟩

theorem raw_minimum_withRawValues (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (raw : Fin 3 → ℚ) (u : Fin 3) :
    rawColumnMinimum (withRawValues score raw) u = raw u := by
  obtain ⟨a, -, heq⟩ := minimum_attained Finset.univ
    (fun a : Fin 6 => withRawValues score raw u a none) targetRates_nonempty
  exact heq.symm

/-- For ANY fixed admitted normalized table, numerical completions admit all
three comparisons simultaneously at all three endpoints. No supplied entry
is replaced by its interval endpoint. The witness values depend on the fixed
normalized minimum and are not new empirical observations. -/
theorem three_raw_completions (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (j : Fin 7) (hj : j = 4 ∨ j = 5) :
    ∃ lower equal higher : ExtendedTable,
      ExtendsNormalized score lower ∧ ExtendsNormalized score equal ∧
      ExtendsNormalized score higher ∧
      ∀ u, rawColumnMinimum lower u < normalizedColumnMinimum (score u) j ∧
        rawColumnMinimum equal u = normalizedColumnMinimum (score u) j ∧
        normalizedColumnMinimum (score u) j < rawColumnMinimum higher u := by
  refine ⟨withRawValues score (fun u => normalizedColumnMinimum (score u) j / 2),
    withRawValues score (fun u => normalizedColumnMinimum (score u) j),
    withRawValues score (fun u => (normalizedColumnMinimum (score u) j + 100) / 2),
    withRawValues_extends score _ ha ?_,
    withRawValues_extends score _ ha ?_,
    withRawValues_extends score _ ha ?_, ?_⟩
  · intro u
    obtain ⟨hl, hu⟩ := normalized_column_interior score ha j hj u
    constructor <;> linarith
  · intro u
    obtain ⟨hl, hu⟩ := normalized_column_interior score ha j hj u
    exact ⟨le_of_lt hl, le_of_lt hu⟩
  · intro u
    obtain ⟨hl, hu⟩ := normalized_column_interior score ha j hj u
    constructor <;> linarith
  · intro u
    obtain ⟨hl, hu⟩ := normalized_column_interior score ha j hj u
    refine ⟨?_, ?_, ?_⟩
    · rw [raw_minimum_withRawValues]
      linarith
    · exact raw_minimum_withRawValues score
        (fun v => normalizedColumnMinimum (score v) j) u
    · rw [raw_minimum_withRawValues]
      linarith

/-- Neither a strictly worse raw minimum nor a raw minimum no worse than the
normalized minimum is entailed. This is a statement about numerical
completions of fixed observations, not possible historical executions. -/
theorem raw_order_not_determined (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (j : Fin 7) (hj : j = 4 ∨ j = 5) (u : Fin 3) :
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      normalizedColumnMinimum (score u) j < rawColumnMinimum extended u) ∧
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      rawColumnMinimum extended u ≤ normalizedColumnMinimum (score u) j) := by
  obtain ⟨lower, equal, higher, hl, he, hh, horders⟩ :=
    three_raw_completions score ha j hj
  constructor
  · intro h
    exact (not_lt_of_ge (le_of_lt (horders u).1)) (h lower hl)
  · intro h
    exact (not_le_of_gt (horders u).2.2) (h higher hh)

/-- The limitation also applies at each FIXED target learning rate; it is
not an artifact of minimizing over rates. A strictly higher raw value is
possible whenever the fixed normalized value is below 100. At 100 the
percentage domain itself excludes a strictly higher value. -/
theorem fixed_rate_raw_order_not_determined (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (j : Fin 7) (u : Fin 3) (a : Fin 6) :
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      score u a j < extended u a none) ∧
    (score u a j < 100 →
      ¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
        extended u a none ≤ score u a j) := by
  have hl : 0 < score u a j :=
    lt_of_lt_of_le (adamw_reading_domain u a j).1 (ha u a j).1
  have hu : score u a j ≤ 100 :=
    (ha u a j).2.trans (adamw_reading_domain u a j).2
  constructor
  · intro h
    have hext := withRawValues_extends score (fun _ => score u a j / 2) ha
      (by intro v; constructor <;> linarith)
    have hbad := h _ hext
    change score u a j < score u a j / 2 at hbad
    linarith
  · intro hlt h
    have hext := withRawValues_extends score (fun _ => (score u a j + 100) / 2) ha
      (by intro v; constructor <;> linarith)
    have hbad := h _ hext
    change (score u a j + 100) / 2 ≤ score u a j at hbad
    linarith

/-- The source-specific conclusion: fixed coefficient identities and a
distinct unreported raw coordinate; complete numerical extensions preserving
all normalized entries; and failure of either order to follow from them. -/
def RawDecayLimits (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (j : Fin 7) (b B : ℝ) (T : Fin 3 → ℝ) : Prop :=
  (∀ u, coefficient (S3ImageNet.decay j) b B (T u) none /
        coefficient (S3ImageNet.decay j) b B (T u) (some j) = Real.sqrt 24 ∧
    normalizedDecay ((S3ImageNet.decay j : ℝ) * Real.sqrt 24) b (B * 24) (T u) =
        coefficient (S3ImageNet.decay j) b B (T u) none ∧
    ∀ d : Fin 7, coefficient (S3ImageNet.decay j) b B (T u) (some d) <
      coefficient (S3ImageNet.decay j) b B (T u) none) ∧
  (∃ lower equal higher : ExtendedTable,
    ExtendsNormalized score lower ∧ ExtendsNormalized score equal ∧
    ExtendsNormalized score higher ∧
    ∀ u, rawColumnMinimum lower u < normalizedColumnMinimum (score u) j ∧
      rawColumnMinimum equal u = normalizedColumnMinimum (score u) j ∧
      normalizedColumnMinimum (score u) j < rawColumnMinimum higher u) ∧
  (∀ u a,
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      score u a j < extended u a none) ∧
    (score u a j < 100 →
      ¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
        extended u a none ≤ score u a j)) ∧
  (∀ u,
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      normalizedColumnMinimum (score u) j < rawColumnMinimum extended u) ∧
    (¬ ∀ extended : ExtendedTable, ExtendsNormalized score extended →
      rawColumnMinimum extended u ≤ normalizedColumnMinimum (score u) j))

theorem raw_decay_limits_of_admitted (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (j : Fin 7) (hj : j = 4 ∨ j = 5) (b B : ℝ) (T : Fin 3 → ℝ)
    (hb : 0 < b) (hB : 0 < B) (hT : ∀ u, 0 < T u) :
    RawDecayLimits score j b B T :=
  ⟨fun u => same_raw_coefficient_properties j hj b B (T u) hb hB (hT u),
    three_raw_completions score ha j hj,
    fun u a => fixed_rate_raw_order_not_determined score ha j u a,
    fun u => raw_order_not_determined score ha j hj u⟩

/-- Locate the coefficient of EVERY retained CIFAR minimizer on the actual
ImageNet axis, by value. No source learning-rate index or epoch budget is
transferred. The existing transfer theorem provides the restriction. -/
theorem source_minimizer_index (cifar : Fin 3 → Fin 6 → Fin 5 → ℚ)
    (score : Fin 3 → Fin 6 → Fin 7 → ℚ)
    (hc : ∀ t a d, (S3Cifar.normReadings t a d).Admits (cifar t a d))
    (ha : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (score u a d))
    (t : Fin 3) (c : Fin 6 × Fin 5)
    (hmin : c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => cifar t c.1 c.2)) :
    ∃ j : Fin 7, S3ImageNet.decay j = S3Cifar.normDecay c.2 ∧ (j = 4 ∨ j = 5) := by
  have hf := transferFindings_of_admitted cifar score hc ha
  have ht : TransferredExcess score (S3Cifar.normDecay c.2) := by
    fin_cases t
    · exact (hf.1 c hmin).2
    · exact (hf.2.1 c hmin).2
    · exact (hf.2.2 c hmin).2
  obtain ⟨j, hj, hbounds⟩ := ht
  refine ⟨j, hj, ?_⟩
  rcases hbounds with h | h
  · exact Or.inl h.1
  · exact Or.inr h.1

/-- Conditional reported-evidence endpoint. Retains all 90 CIFAR and all
252 ImageNet entries, their designated-quantity equalities, and both existing
findings. For each retained source minimizer, the same normalized coefficient
has the raw-decay limitation at EVERY target endpoint. Batch size 128 comes
from the existing meaning; positive training count and common normalization
horizons remain explicit model parameters. No raw observation is assumed. -/
theorem reported_imagenet_raw_decay_limits (cifarNorm adamw sgdw : Fin 3 → DesignatedRuns)
    (hc : ∀ t a d, ReportedHolds (S3Cifar.normObservation t a d) (cifarNorm t).runs)
    (ha : ∀ u a d, ReportedHolds (S3ImageNet.adamwObservation u a d) (adamw u).runs)
    (hs : ∀ u a d, ReportedHolds (S3ImageNet.sgdwObservation u a d) (sgdw u).runs)
    (B : ℝ) (T : Fin 3 → ℝ) (hB : 0 < B) (hT : ∀ u, 0 < T u) :
    ∃ (cifarScore : Fin 3 → Fin 6 → Fin 5 → ℚ)
        (adamwScore sgdwScore : Fin 3 → Fin 6 → Fin 7 → ℚ),
      (∀ t a d, (S3Cifar.normObservation t a d).meaning.quantity (cifarNorm t).runs =
          some (cifarScore t a d) ∧ (S3Cifar.normReadings t a d).Admits (cifarScore t a d)) ∧
      (∀ u a d, (S3ImageNet.adamwObservation u a d).meaning.quantity (adamw u).runs =
          some (adamwScore u a d) ∧ (S3ImageNet.adamwReadings u a d).Admits (adamwScore u a d)) ∧
      (∀ u a d, (S3ImageNet.sgdwObservation u a d).meaning.quantity (sgdw u).runs =
          some (sgdwScore u a d) ∧ (S3ImageNet.sgdwReadings u a d).Admits (sgdwScore u a d)) ∧
      ImageNetFindings adamwScore sgdwScore ∧ TransferFindings cifarScore adamwScore ∧
      (∀ (t : Fin 3) (c : Fin 6 × Fin 5),
        c ∈ minimizers Finset.univ (fun c : Fin 6 × Fin 5 => cifarScore t c.1 c.2) →
        ∃ j : Fin 7, S3ImageNet.decay j = S3Cifar.normDecay c.2 ∧
          RawDecayLimits adamwScore j 128 B T) := by
  obtain ⟨cifarScore, adamwScore, sgdwScore, hcs, has, hss, hif, htf⟩ :=
    reported_normalization_transfer cifarNorm adamw sgdw hc ha hs
  have hca : ∀ t a d, (S3Cifar.normReadings t a d).Admits (cifarScore t a d) :=
    fun t a d => (hcs t a d).2
  have haa : ∀ u a d, (S3ImageNet.adamwReadings u a d).Admits (adamwScore u a d) :=
    fun u a d => (has u a d).2
  refine ⟨cifarScore, adamwScore, sgdwScore, hcs, has, hss, hif, htf, ?_⟩
  intro t c hmin
  obtain ⟨j, hj, hjindex⟩ := source_minimizer_index cifarScore adamwScore hca haa t c hmin
  exact ⟨j, hj, raw_decay_limits_of_admitted adamwScore haa j hjindex 128 B T
    (by norm_num) hB hT⟩

end AdamW.ReportedImageNetRawDecayLimits
