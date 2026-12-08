import AdamW.Evidence
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

noncomputable section

namespace AdamW

open scoped BigOperators

/-- A finite probability model. The weights are mathematical probabilities,
not inferred from an observed table merely by counting its rows. -/
structure FiniteLaw (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

def FiniteLaw.expectation {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (X : Ω → ℝ) : ℝ := ∑ ω, P.weight ω * X ω

def FiniteLaw.probability {Ω : Type*} [Fintype Ω] (P : FiniteLaw Ω)
    (event : Ω → Prop) [DecidablePred event] : ℝ :=
  ∑ ω, if event ω then P.weight ω else 0

theorem FiniteLaw.expectation_nonneg {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X : Ω → ℝ) (hX : ∀ ω, 0 ≤ X ω) :
    0 ≤ P.expectation X := by
  exact Finset.sum_nonneg (fun ω _ => mul_nonneg (P.nonneg ω) (hX ω))

/-- A finite-law second-moment bound with the complete event quantifier. -/
theorem FiniteLaw.squared_tail_bound {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X : Ω → ℝ) (r : ℝ) (hr : 0 < r) :
    P.probability (fun ω => r ^ 2 ≤ X ω ^ 2) ≤
      P.expectation (fun ω => X ω ^ 2) / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  apply (le_div_iff₀ hr2).mpr
  unfold probability expectation
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro ω _
  split_ifs with h
  · exact mul_le_mul_of_nonneg_left h (P.nonneg ω)
  · simp only [zero_mul]
    exact mul_nonneg (P.nonneg ω) (sq_nonneg (X ω))

/-- If the true candidate-minus-baseline mean is nonnegative, the probability
of reporting superiority using estimate + radius < 0 is bounded by MSE/radius².
No hypothesis asserts that the candidate is superior. -/
theorem FiniteLaw.false_superiority_bound {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (estimate : Ω → ℝ) (trueMean radius : ℝ)
    (hnull : 0 ≤ trueMean) (hr : 0 < radius) :
    P.probability (fun ω => estimate ω + radius < 0) ≤
      P.expectation (fun ω => (estimate ω - trueMean) ^ 2) / radius ^ 2 := by
  have hsub : P.probability (fun ω => estimate ω + radius < 0) ≤
      P.probability (fun ω => radius ^ 2 ≤ (estimate ω - trueMean) ^ 2) := by
    unfold probability
    apply Finset.sum_le_sum
    intro ω _
    split_ifs with hreject htail htail
    · rfl
    · exfalso
      apply htail
      have hle : radius ≤ -(estimate ω - trueMean) := by linarith
      nlinarith [sq_nonneg (radius + (estimate ω - trueMean))]
    · exact P.nonneg ω
    · rfl
  exact hsub.trans (P.squared_tail_bound (fun ω => estimate ω - trueMean) radius hr)

theorem FiniteLaw.expectation_add {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X Y : Ω → ℝ) :
    P.expectation (fun ω => X ω + Y ω) = P.expectation X + P.expectation Y := by
  simp [expectation, mul_add, Finset.sum_add_distrib]

theorem FiniteLaw.expectation_sub {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X Y : Ω → ℝ) :
    P.expectation (fun ω => X ω - Y ω) = P.expectation X - P.expectation Y := by
  simp [expectation, mul_sub, Finset.sum_sub_distrib]

theorem FiniteLaw.expectation_const {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (c : ℝ) : P.expectation (fun _ => c) = c := by
  rw [expectation, ← Finset.sum_mul, P.total, one_mul]

theorem FiniteLaw.expectation_const_mul {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (c : ℝ) (X : Ω → ℝ) :
    P.expectation (fun ω => c * X ω) = c * P.expectation X := by
  simp only [expectation, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem FiniteLaw.expectation_div {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X : Ω → ℝ) (c : ℝ) :
    P.expectation (fun ω => X ω / c) = P.expectation X / c := by
  simp only [expectation, Finset.sum_div, mul_div_assoc]

theorem FiniteLaw.expectation_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι]
    (P : FiniteLaw Ω) (X : ι → Ω → ℝ) :
    P.expectation (fun ω => ∑ i, X i ω) = ∑ i, P.expectation (X i) := by
  simp only [expectation, Finset.mul_sum]
  exact Finset.sum_comm

def sampleMean {Ω : Type*} {n : ℕ} (X : Fin n → Ω → ℝ) (ω : Ω) : ℝ :=
  (∑ i, X i ω) / n

/-- Exact MSE of a mean of uncorrelated centered observations. The uncorrelated
condition is a property of the sampling law, not of the observed row count. -/
theorem FiniteLaw.sampleMean_mse {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteLaw Ω) (X : Fin n → Ω → ℝ) (μ : ℝ) (hn : 0 < n)
    (hcross : ∀ i j, i ≠ j →
      P.expectation (fun ω => (X i ω - μ) * (X j ω - μ)) = 0) :
    P.expectation (fun ω => (sampleMean X ω - μ) ^ 2) =
      (∑ i, P.expectation (fun ω => (X i ω - μ) ^ 2)) / (n : ℝ) ^ 2 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hc (ω : Ω) : sampleMean X ω - μ = (∑ i, (X i ω - μ)) / n := by
    simp only [sampleMean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  simp_rw [hc, div_pow, pow_two (∑ i : Fin n, (X i _ - μ)), Fintype.sum_mul_sum]
  rw [P.expectation_div, P.expectation_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [P.expectation_sum]
  rw [Finset.sum_eq_single i]
  · simp [pow_two]
  · intro j _ hji
    exact hcross i j (Ne.symm hji)
  · simp

/-- A paired observation bounded in [-1,1] has variance at most one. -/
theorem FiniteLaw.centered_secondMoment_le_one {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X : Ω → ℝ) (μ : ℝ)
    (hmean : P.expectation X = μ) (hbound : ∀ ω, -1 ≤ X ω ∧ X ω ≤ 1) :
    P.expectation (fun ω => (X ω - μ) ^ 2) ≤ 1 := by
  have heq (ω) : (X ω - μ) ^ 2 = X ω ^ 2 - (2 * μ) * X ω + μ ^ 2 := by ring
  simp_rw [heq]
  rw [P.expectation_add, P.expectation_sub, P.expectation_const_mul,
    P.expectation_const, hmean]
  have hsq : P.expectation (fun ω => X ω ^ 2) ≤ 1 := by
    rw [← P.expectation_const 1]
    apply Finset.sum_le_sum
    intro ω _
    apply mul_le_mul_of_nonneg_left _ (P.nonneg ω)
    obtain ⟨hl, hu⟩ := hbound ω
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - X ω) (by linarith : 0 ≤ 1 + X ω)]
  nlinarith [sq_nonneg μ]

/-- Finite-sample error control for paired differences, under common expectation,
boundedness, and zero cross-covariances. It does not assume superiority. -/
theorem FiniteLaw.paired_false_superiority_bound {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteLaw Ω) (X : Fin n → Ω → ℝ) (μ r : ℝ) (hn : 0 < n)
    (hmean : ∀ i, P.expectation (X i) = μ)
    (hbound : ∀ i ω, -1 ≤ X i ω ∧ X i ω ≤ 1)
    (hcross : ∀ i j, i ≠ j →
      P.expectation (fun ω => (X i ω - μ) * (X j ω - μ)) = 0)
    (hnull : 0 ≤ μ) (hr : 0 < r) :
    P.probability (fun ω => sampleMean X ω + r < 0) ≤
      1 / ((n : ℝ) * r ^ 2) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (∑ i, P.expectation (fun ω => (X i ω - μ) ^ 2)) ≤ (n : ℝ) := by
    calc
      _ ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum
        (fun i _ => P.centered_secondMoment_le_one (X i) μ (hmean i) (hbound i))
      _ = (n : ℝ) := by simp
  have hbase := P.false_superiority_bound (sampleMean X) μ r hnull hr
  rw [P.sampleMean_mse X μ hn hcross] at hbase
  calc
    _ ≤ ((∑ i, P.expectation (fun ω => (X i ω - μ) ^ 2)) / (n : ℝ) ^ 2) / r ^ 2 := hbase
    _ ≤ ((n : ℝ) / (n : ℝ) ^ 2) / r ^ 2 := by gcongr
    _ = 1 / ((n : ℝ) * r ^ 2) := by field_simp

theorem FiniteLaw.centered_product_zero {Ω : Type*} [Fintype Ω]
    (P : FiniteLaw Ω) (X Y : Ω → ℝ) (μ : ℝ)
    (hX : P.expectation X = μ) (hY : P.expectation Y = μ)
    (hprod : P.expectation (fun ω => X ω * Y ω) = P.expectation X * P.expectation Y) :
    P.expectation (fun ω => (X ω - μ) * (Y ω - μ)) = 0 := by
  have heq (ω) : (X ω - μ) * (Y ω - μ) =
      X ω * Y ω - μ * X ω - μ * Y ω + μ ^ 2 := by ring
  simp_rw [heq]
  rw [P.expectation_add, P.expectation_sub, P.expectation_sub,
    P.expectation_const_mul, P.expectation_const_mul, P.expectation_const, hprod, hX, hY]
  ring

/-- A calibrated decision rule. The target is the expectation of the first
paired observation, common to all observations. The second-order factorization
is implied by independent sampling but must be justified for an actual design. -/
theorem FiniteLaw.paired_decision_error_le {Ω : Type*} [Fintype Ω] {n : ℕ}
    (P : FiniteLaw Ω) (X : Fin n → Ω → ℝ) (hn : 0 < n)
    (δ : ℝ) (hδ : 0 < δ)
    (hmean : ∀ i, P.expectation (X i) = P.expectation (X ⟨0, hn⟩))
    (hbound : ∀ i ω, -1 ≤ X i ω ∧ X i ω ≤ 1)
    (hprod : ∀ i j, i ≠ j → P.expectation (fun ω => X i ω * X j ω) =
      P.expectation (X i) * P.expectation (X j))
    (hnull : 0 ≤ P.expectation (X ⟨0, hn⟩)) :
    P.probability (fun ω => sampleMean X ω + Real.sqrt (1 / ((n : ℝ) * δ)) < 0) ≤ δ := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : 0 < (1 : ℝ) / ((n : ℝ) * δ) := div_pos zero_lt_one (mul_pos hnR hδ)
  have hcross i j hij := P.centered_product_zero (X i) (X j)
    (P.expectation (X ⟨0, hn⟩)) (hmean i) (hmean j) (hprod i j hij)
  have h := P.paired_false_superiority_bound X (P.expectation (X ⟨0, hn⟩))
    (Real.sqrt (1 / ((n : ℝ) * δ))) hn hmean hbound hcross hnull (Real.sqrt_pos.2 hp)
  rw [Real.sq_sqrt (le_of_lt hp)] at h
  convert h using 1
  field_simp

end AdamW
