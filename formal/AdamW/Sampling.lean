import AdamW.Evidence
import Mathlib.Probability.Moments.SubGaussian

/-! Paired error differences, independent sampling, and one-sided error control. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace AdamW.Sampling

/-- Candidate error minus baseline error, evaluated on the same sampling unit. -/
def pairedDifference {Z : Type*} (baseline candidate : Z → ℝ) (z : Z) : ℝ :=
  candidate z - baseline z

/-- The inferential target is an integral under the declared sampling law. -/
def targetMean {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    (baseline candidate : Z → ℝ) : ℝ :=
  ∫ z, pairedDifference baseline candidate z ∂ν

/-- All inferential results below require `0 < n`. -/
def sampleMean {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / n

theorem pairedDifference_mem_Icc {Z : Type*} (baseline candidate : Z → ℝ) (z : Z)
    (hb : baseline z ∈ Set.Icc 0 1) (hc : candidate z ∈ Set.Icc 0 1) :
    pairedDifference baseline candidate z ∈ Set.Icc (-1) 1 := by
  simp only [pairedDifference, Set.mem_Icc] at *
  constructor <;> linarith [hb.1, hb.2, hc.1, hc.2]

/-- Exact rational classification rates remain in the unit interval after casting. -/
theorem classificationRate_mem_Icc (c : ClassificationCounts) (metric : ClassificationMetric) :
    (c.rate metric : ℝ) ∈ Set.Icc 0 1 := by
  have h := c.rate_bounds
  cases metric with
  | top1 =>
    change (0 : ℝ) ≤ (c.top1Rate : ℝ) ∧ (c.top1Rate : ℝ) ≤ 1
    exact ⟨by exact_mod_cast h.1.trans h.2.1, by exact_mod_cast h.2.2⟩
  | top5 =>
    change (0 : ℝ) ≤ (c.top5Rate : ℝ) ∧ (c.top5Rate : ℝ) ≤ 1
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2.1.trans h.2.2⟩

theorem classificationDifference_mem_Icc (baseline candidate : ClassificationCounts)
    (metric : ClassificationMetric) :
    ((candidate.rate metric - baseline.rate metric : ℚ) : ℝ) ∈ Set.Icc (-1) 1 := by
  rw [Rat.cast_sub]
  exact pairedDifference_mem_Icc (fun _ : Unit => (baseline.rate metric : ℝ))
    (fun _ : Unit => (candidate.rate metric : ℝ)) ()
    (classificationRate_mem_Icc baseline metric) (classificationRate_mem_Icc candidate metric)

section Independent

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} {X : Fin n → Ω → ℝ}

theorem measurable_sampleMean (hm : ∀ i, Measurable (X i)) : Measurable (sampleMean X) := by
  exact (Finset.measurable_fun_sum Finset.univ (fun i _ => hm i)).div_const _

theorem measurableSet_decision (hm : ∀ i, Measurable (X i)) (radius : ℝ) :
    MeasurableSet {ω | sampleMean X ω + radius < 0} :=
  measurableSet_lt ((measurable_sampleMean hm).add_const radius) measurable_const

theorem integrable_sampleMean (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1) :
    Integrable (sampleMean X) P :=
  (integrable_finsetSum Finset.univ (fun i _ => Integrable.of_mem_Icc (-1) 1
    (hm i).aemeasurable (hb i))).div_const _

/-- Integrability and unbiasedness of the estimator are consequences of the
bounded observations and their common expectation. -/
theorem integral_sampleMean (hn : 0 < n) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1)
    (θ : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = θ) :
    ∫ ω, sampleMean X ω ∂P = θ := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  simp only [sampleMean, integral_div]
  rw [integral_finsetSum _ (fun i _ => Integrable.of_mem_Icc (-1) 1
    (hm i).aemeasurable (hb i))]
  simp [hmean, hn0]

/-- Hoeffding's lemma specialized to a paired error difference. The
sub-Gaussian parameter one is derived, not part of a sampling assumption. -/
theorem centered_subGaussian {Y : Ω → ℝ} (hm : Measurable Y)
    (hb : ∀ᵐ ω ∂P, Y ω ∈ Set.Icc (-1) 1) :
    HasSubgaussianMGF (fun ω => Y ω - ∫ z, Y z ∂P) 1 P := by
  have h := hasSubgaussianMGF_of_mem_Icc hm.aemeasurable hb
  norm_num at h
  exact h

/-- A lower-tail bound for independent paired differences with a common
expectation. Independence is across sampling units, not within each pair. -/
theorem sampleMean_lower_tail (hn : 0 < n) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1)
    (hi : iIndepFun X P) (θ : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = θ)
    (radius : ℝ) (hr : 0 ≤ radius) :
    P.real {ω | sampleMean X ω ≤ θ - radius} ≤
      Real.exp (-((n : ℝ) * radius ^ 2) / 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hcenter i : HasSubgaussianMGF (fun ω => θ - X i ω) 1 P := by
    have h := (centered_subGaussian (hm i) (hb i)).neg
    exact h.congr (ae_of_all _ (fun ω => by simp [Pi.neg_apply, hmean i, neg_sub]))
  have hi' : iIndepFun (fun i ω => θ - X i ω) P :=
    hi.comp (fun _ x => θ - x) (fun _ => measurable_const.sub measurable_id)
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hi'
    (s := Finset.univ) (c := fun _ => 1) (fun i _ => hcenter i)
    (mul_nonneg hnR.le hr)
  have hevent : {ω | sampleMean X ω ≤ θ - radius} =
      {ω | (n : ℝ) * radius ≤ ∑ i : Fin n, (θ - X i ω)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, sampleMean, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [div_le_iff₀ hnR]
    constructor <;> intro h <;> nlinarith
  rw [hevent]
  convert htail using 1
  simp only [Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, NNReal.coe_natCast]
  congr 1
  field_simp

/-- Under the null target mean, reporting superiority with a nonnegative margin
has a derived exponential type-I error bound. -/
theorem false_superiority_bound (hn : 0 < n) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1)
    (hi : iIndepFun X P) (θ : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = θ)
    (hnull : 0 ≤ θ) (radius : ℝ) (hr : 0 ≤ radius) :
    P.real {ω | sampleMean X ω + radius < 0} ≤
      Real.exp (-((n : ℝ) * radius ^ 2) / 2) := by
  apply le_trans (measureReal_mono (show {ω | sampleMean X ω + radius < 0} ⊆
    {ω | sampleMean X ω ≤ θ - radius} from fun ω h => by
      change sampleMean X ω + radius < 0 at h
      change sampleMean X ω ≤ θ - radius
      linarith))
  exact sampleMean_lower_tail hn hm hb hi θ hmean radius hr

end Independent

/-- A one-sided Hoeffding radius for `n` differences in `[-1,1]`.
Its error-control theorem requires `n > 0` and `0 < δ ≤ 1`. -/
def confidenceRadius (n : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt (-(2 * Real.log δ) / n)

theorem exp_confidenceRadius (n : ℕ) (hn : 0 < n) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Real.exp (-((n : ℝ) * confidenceRadius n δ ^ 2) / 2) = δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos hδ.le hδ1
  have harg : 0 ≤ -(2 * Real.log δ) / (n : ℝ) :=
    div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hlog)) hnR.le
  rw [confidenceRadius, Real.sq_sqrt harg]
  have heq : -((n : ℝ) * (-(2 * Real.log δ) / n)) / 2 = Real.log δ := by
    field_simp
  rw [heq, Real.exp_log hδ]

theorem false_superiority_le_delta {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ} {X : Fin n → Ω → ℝ}
    (hn : 0 < n) (hm : ∀ i, Measurable (X i))
    (hb : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Set.Icc (-1) 1)
    (hi : iIndepFun X P) (θ : ℝ) (hmean : ∀ i, ∫ ω, X i ω ∂P = θ)
    (hnull : 0 ≤ θ) (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | sampleMean X ω + confidenceRadius n δ < 0} ≤ δ := by
  have h := false_superiority_bound hn hm hb hi θ hmean hnull
    (confidenceRadius n δ) (Real.sqrt_nonneg _)
  rwa [exp_confidenceRadius n hn δ hδ hδ1] at h

section ProductSampling

variable {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]

theorem targetMean_eq_sub (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate)
    (hbb : ∀ᵐ z ∂ν, baseline z ∈ Set.Icc 0 1)
    (hcb : ∀ᵐ z ∂ν, candidate z ∈ Set.Icc 0 1) :
    targetMean ν baseline candidate = (∫ z, candidate z ∂ν) - ∫ z, baseline z ∂ν :=
  integral_sub (Integrable.of_mem_Icc 0 1 hc.aemeasurable hcb)
    (Integrable.of_mem_Icc 0 1 hb.aemeasurable hbb)

/-- Independent draws of the entire paired sampling unit. Correlation between
candidate and baseline errors on the same unit is permitted. -/
def iidLaw (n : ℕ) : Measure (Fin n → Z) := Measure.pi (fun _ => ν)

instance iidLaw_isProbabilityMeasure (n : ℕ) : IsProbabilityMeasure (iidLaw ν n) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : Fin n => ν)))

def iidDifference (baseline candidate : Z → ℝ) {n : ℕ} :
    Fin n → (Fin n → Z) → ℝ :=
  fun i ω => pairedDifference baseline candidate (ω i)

theorem iidDifference_measurable (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate) {n : ℕ} (i : Fin n) :
    Measurable (iidDifference baseline candidate i) :=
  (hc.sub hb).comp (measurable_pi_apply i)

theorem iidDifference_independent (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate) (n : ℕ) :
    iIndepFun (iidDifference baseline candidate (n := n)) (iidLaw ν n) :=
  iIndepFun_pi (fun _ => (hc.sub hb).aemeasurable)

theorem iidDifference_identDistrib (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate) {n : ℕ} (i : Fin n) :
    IdentDistrib (iidDifference baseline candidate i) (pairedDifference baseline candidate)
      (iidLaw ν n) ν := by
  have hcoord : IdentDistrib (fun ω : Fin n → Z => ω i) id (iidLaw ν n) ν := by
    refine ⟨(measurable_pi_apply i).aemeasurable, aemeasurable_id, ?_⟩
    simpa [iidLaw] using (measurePreserving_eval (fun _ : Fin n => ν) i).map_eq
  exact hcoord.comp (hc.sub hb)

theorem iidDifference_bounded (baseline candidate : Z → ℝ)
    (hb : ∀ᵐ z ∂ν, baseline z ∈ Set.Icc 0 1)
    (hc : ∀ᵐ z ∂ν, candidate z ∈ Set.Icc 0 1) {n : ℕ} (i : Fin n) :
    ∀ᵐ ω ∂iidLaw ν n, iidDifference baseline candidate i ω ∈ Set.Icc (-1) 1 := by
  have hp : ∀ᵐ z ∂ν, pairedDifference baseline candidate z ∈ Set.Icc (-1) 1 := by
    filter_upwards [hb, hc] with z hbz hcz
    exact pairedDifference_mem_Icc baseline candidate z hbz hcz
  exact (measurePreserving_eval (fun _ : Fin n => ν) i).quasiMeasurePreserving.ae hp

theorem iid_sampleMean_expectation (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate)
    (hbb : ∀ᵐ z ∂ν, baseline z ∈ Set.Icc 0 1)
    (hcb : ∀ᵐ z ∂ν, candidate z ∈ Set.Icc 0 1) (n : ℕ) (hn : 0 < n) :
    ∫ ω, sampleMean (iidDifference baseline candidate) ω ∂iidLaw ν n =
      targetMean ν baseline candidate :=
  integral_sampleMean hn (iidDifference_measurable baseline candidate hb hc)
    (iidDifference_bounded ν baseline candidate hbb hcb)
    (targetMean ν baseline candidate)
    (fun i => (iidDifference_identDistrib ν baseline candidate hb hc i).integral_eq)

/-- The product sampling model supplies independence and the target expectation;
neither is inferred from an observed table. -/
theorem iid_false_superiority_le_delta (baseline candidate : Z → ℝ)
    (hb : Measurable baseline) (hc : Measurable candidate)
    (hbb : ∀ᵐ z ∂ν, baseline z ∈ Set.Icc 0 1)
    (hcb : ∀ᵐ z ∂ν, candidate z ∈ Set.Icc 0 1)
    (n : ℕ) (hn : 0 < n) (hnull : 0 ≤ targetMean ν baseline candidate)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (iidLaw ν n).real {ω | sampleMean (iidDifference baseline candidate) ω +
      confidenceRadius n δ < 0} ≤ δ := by
  exact false_superiority_le_delta hn
    (iidDifference_measurable baseline candidate hb hc)
    (iidDifference_bounded ν baseline candidate hbb hcb)
    (iidDifference_independent ν baseline candidate hb hc n)
    (targetMean ν baseline candidate)
    (fun i => (iidDifference_identDistrib ν baseline candidate hb hc i).integral_eq)
    hnull δ hδ hδ1

/-- Classification-count observations, such as paired training replicates on
a fixed benchmark, satisfy the boundedness premise for either error metric. -/
theorem iid_classification_false_superiority_le_delta
    (baseline candidate : Z → ClassificationCounts) (metric : ClassificationMetric)
    (hb : Measurable (fun z => ((baseline z).rate metric : ℝ)))
    (hc : Measurable (fun z => ((candidate z).rate metric : ℝ)))
    (n : ℕ) (hn : 0 < n)
    (hnull : 0 ≤ targetMean ν (fun z => ((baseline z).rate metric : ℝ))
      (fun z => ((candidate z).rate metric : ℝ)))
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (iidLaw ν n).real {ω | sampleMean
      (iidDifference (fun z => ((baseline z).rate metric : ℝ))
        (fun z => ((candidate z).rate metric : ℝ))) ω + confidenceRadius n δ < 0} ≤ δ :=
  iid_false_superiority_le_delta ν _ _ hb hc
    (ae_of_all _ (fun z => classificationRate_mem_Icc (baseline z) metric))
    (ae_of_all _ (fun z => classificationRate_mem_Icc (candidate z) metric))
    n hn hnull δ hδ hδ1

end ProductSampling

section FiniteFamily

variable {Ω K : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n : ℕ} (family : Finset K) (X : K → Fin n → Ω → ℝ) (θ radius : K → ℝ)

/-- Simultaneous control over a fixed finite family. Dependence between
candidates is allowed; independence across observations is required for each. -/
theorem simultaneous_false_superiority_bound (hn : 0 < n)
    (hm : ∀ k ∈ family, ∀ i, Measurable (X k i))
    (hb : ∀ k ∈ family, ∀ i, ∀ᵐ ω ∂P, X k i ω ∈ Set.Icc (-1) 1)
    (hi : ∀ k ∈ family, iIndepFun (X k) P)
    (hmean : ∀ k ∈ family, ∀ i, ∫ ω, X k i ω ∂P = θ k)
    (hr : ∀ k ∈ family, 0 ≤ radius k) :
    P.real {ω | ∃ k ∈ family, 0 ≤ θ k ∧ sampleMean (X k) ω + radius k < 0} ≤
      ∑ k ∈ family, Real.exp (-((n : ℝ) * radius k ^ 2) / 2) := by
  classical
  let E : K → Set Ω := fun k => {ω | 0 ≤ θ k ∧ sampleMean (X k) ω + radius k < 0}
  have heq : {ω | ∃ k ∈ family, 0 ≤ θ k ∧ sampleMean (X k) ω + radius k < 0} =
      ⋃ k ∈ family, E k := by
    ext ω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, E, exists_prop]
  rw [heq]
  apply (measureReal_biUnion_finset_le family E).trans
  apply Finset.sum_le_sum
  intro k hk
  by_cases hnull : 0 ≤ θ k
  · simpa [E, hnull] using
      false_superiority_bound hn (hm k hk) (hb k hk) (hi k hk) (θ k) (hmean k hk)
        hnull (radius k) (hr k hk)
  · simp [E, hnull, (Real.exp_pos _).le]

/-- Bonferroni calibration permits selection among the fixed family using
the same observations, with total one-sided error at most `δ`. -/
theorem simultaneous_false_superiority_le_delta (hn : 0 < n) (hfamily : family.Nonempty)
    (hm : ∀ k ∈ family, ∀ i, Measurable (X k i))
    (hb : ∀ k ∈ family, ∀ i, ∀ᵐ ω ∂P, X k i ω ∈ Set.Icc (-1) 1)
    (hi : ∀ k ∈ family, iIndepFun (X k) P)
    (hmean : ∀ k ∈ family, ∀ i, ∫ ω, X k i ω ∂P = θ k)
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    P.real {ω | ∃ k ∈ family, 0 ≤ θ k ∧ sampleMean (X k) ω +
      confidenceRadius n (δ / family.card) < 0} ≤ δ := by
  have hmR : (0 : ℝ) < family.card := by exact_mod_cast Finset.card_pos.mpr hfamily
  have hm1 : (1 : ℝ) ≤ family.card := by exact_mod_cast Finset.card_pos.mpr hfamily
  have hδm : 0 < δ / (family.card : ℝ) := div_pos hδ hmR
  have hδm1 : δ / (family.card : ℝ) ≤ 1 := (div_le_one hmR).mpr (hδ1.trans hm1)
  have h := simultaneous_false_superiority_bound family X θ
    (fun _ => confidenceRadius n (δ / family.card)) hn hm hb hi hmean
    (fun _ _ => Real.sqrt_nonneg _)
  simp only [exp_confidenceRadius n hn _ hδm hδm1, Finset.sum_const,
    nsmul_eq_mul] at h
  have hcancel : (family.card : ℝ) * (δ / family.card) = δ := by field_simp
  rwa [hcancel] at h

/-- A measurable selection rule taking values in the declared family inherits
the simultaneous bound, even when the selection uses these observations. -/
theorem selected_false_superiority_le_delta (hn : 0 < n) (hfamily : family.Nonempty)
    (hm : ∀ k ∈ family, ∀ i, Measurable (X k i))
    (hb : ∀ k ∈ family, ∀ i, ∀ᵐ ω ∂P, X k i ω ∈ Set.Icc (-1) 1)
    (hi : ∀ k ∈ family, iIndepFun (X k) P)
    (hmean : ∀ k ∈ family, ∀ i, ∫ ω, X k i ω ∂P = θ k)
    (selected : Ω → K) (hselected : ∀ ω, selected ω ∈ family)
    (hmeas : ∀ k ∈ family, MeasurableSet {ω | selected ω = k})
    (δ : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    MeasurableSet {ω | 0 ≤ θ (selected ω) ∧ sampleMean (X (selected ω)) ω +
      confidenceRadius n (δ / family.card) < 0} ∧
    P.real {ω | 0 ≤ θ (selected ω) ∧ sampleMean (X (selected ω)) ω +
      confidenceRadius n (δ / family.card) < 0} ≤ δ := by
  classical
  constructor
  · have heq : {ω | 0 ≤ θ (selected ω) ∧ sampleMean (X (selected ω)) ω +
        confidenceRadius n (δ / family.card) < 0} =
        ⋃ k ∈ family, {ω | selected ω = k} ∩
          {ω | 0 ≤ θ k ∧ sampleMean (X k) ω + confidenceRadius n (δ / family.card) < 0} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      constructor
      · intro h
        exact ⟨selected ω, hselected ω, rfl, h⟩
      · rintro ⟨k, _, hk, h⟩
        simpa [hk] using h
    rw [heq]
    apply MeasurableSet.biUnion (Finset.countable_toSet family)
    intro k hk
    apply (hmeas k hk).inter
    by_cases hnull : 0 ≤ θ k
    · simpa [hnull] using measurableSet_decision (hm k hk)
        (confidenceRadius n (δ / family.card))
    · simp [hnull]
  · apply le_trans (measureReal_mono (show
        {ω | 0 ≤ θ (selected ω) ∧ sampleMean (X (selected ω)) ω +
          confidenceRadius n (δ / family.card) < 0} ⊆
        {ω | ∃ k ∈ family, 0 ≤ θ k ∧ sampleMean (X k) ω +
          confidenceRadius n (δ / family.card) < 0} from
      fun ω h => ⟨selected ω, hselected ω, h⟩))
    exact simultaneous_false_superiority_le_delta family X θ hn hfamily hm hb hi hmean δ hδ hδ1

end FiniteFamily

end AdamW.Sampling
