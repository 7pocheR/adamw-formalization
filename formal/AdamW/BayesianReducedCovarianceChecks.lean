import AdamW.BayesianReducedCovariance

/-!
# Examples and exclusions for the reduced covariance construction

These are exact-real, synthetic mathematical instances. They are not measured
experimental observations or assertions about Algorithm 2's finite-time state.
-/

noncomputable section

open Matrix
open scoped MatrixOrder

namespace AdamW.BayesianReducedCovarianceChecks

open AdamW.BayesianAdamSteadyState AdamW.BayesianReducedCovariance

/-- A nonvacuous solution: the pp variance is 19/100 of rho/2. -/
theorem smallVariance_reduced :
    ReducedEquation 180 1 1 0 18 (9 / 10) (19 / 200) := by
  apply (reducedEquation_iff 180 1 1 0 18 (9 / 10) (19 / 200)).mpr
  norm_num

/-- The same solution is an actual positive-semidefinite matrix, established
by an explicit factorization with a positive diagonal middle matrix. -/
theorem smallVariance_posSemidef :
    (covariance 18 (9 / 10) (19 / 200)).PosSemidef := by
  let L : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 1 / 20, 1]
  let D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![18, 1 / 20]
  have hD : D.PosSemidef := by
    dsimp [D]
    apply Matrix.PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num
  have hprod : (L * D * L.transpose).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      hD.mul_mul_conjTranspose_same L
  have heq : L * D * L.transpose = covariance 18 (9 / 10) (19 / 200) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [L, D, covariance, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul_diagonal]
  rw [heq] at hprod
  exact hprod

theorem smallVariance_domain : VarianceDomain 18 (9 / 10) (19 / 200) :=
  varianceDomain_of_posSemidef smallVariance_posSemidef

theorem smallVariance_enclosure :
    1 * Real.sqrt (1 - (19 / 100 : ℝ)) / Real.sqrt 1 ≤ (9 / 10 : ℝ) ∧
      (9 / 10 : ℝ) ≤ 1 / Real.sqrt 1 := by
  exact cross_gain_enclosure (eta := 180) (a := 18) (c := 19 / 200)
    (by norm_num) (by norm_num) (by norm_num) smallVariance_reduced
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem smallVariance_error :
    0 ≤ (1 : ℝ) - 9 / 10 ∧ (1 : ℝ) - 9 / 10 ≤ 19 / 100 := by
  simpa using cross_gain_error (epsilon := 19 / 100)
    (by norm_num : (0 : ℝ) < 180) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1) smallVariance_reduced
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The cross gain is not exactly the leading-order value in this covariance. -/
theorem smallVariance_cross_not_leading : (9 / 10 : ℝ) ≠ 1 / Real.sqrt 1 := by
  norm_num

/-- The direct score contribution is nonzero for the supplied nonzero score. -/
theorem smallVariance_direct_term : (18 : ℝ) * 2 = 36 := by norm_num

/-- The full reduced equations determine the combined coefficient without
assuming a coefficient correspondence. -/
theorem smallVariance_coefficient : (180 : ℝ) * (9 / 10) / 1 + 18 = 180 := by
  simpa using combined_coefficient_eq (by norm_num : (0 : ℝ) < 180)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 18) smallVariance_reduced

theorem smallVariance_fixed_update (decay score w : ℝ) :
    (modifiedStep decay 180 1 18 (9 / 10) score (w, 9 / 10 * score)).1 =
      (1 - decay) * w + 180 * score := by
  have hfix : (modifiedStep decay 180 1 18 (9 / 10) score
      (w, 9 / 10 * score)).2 = 9 / 10 * score := by
    simp [modifiedStep]
  simpa using modified_weight_eq_full_reduced (by norm_num : (0 : ℝ) < 180)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) ≤ 18) smallVariance_reduced decay score w
    (9 / 10 * score) hfix

/-- Instantiates the bound whose reference retains the direct coefficient. -/
theorem smallVariance_fixed_update_bound (decay score w : ℝ) :
    |(modifiedStep decay 180 1 18 (9 / 10) score (w, 9 / 10 * score)).1 -
        ((1 - decay) * w + (180 / Real.sqrt 1 + 18) * score)| ≤
      (19 / 100 : ℝ) * (180 / Real.sqrt 1) * |score| := by
  apply modified_weight_error (eta := 180) (rho := 1) (h := 1)
    (a := 18) (b := 9 / 10) (c := 19 / 200) (epsilon := 19 / 100)
    (by norm_num) (by norm_num) (by norm_num) smallVariance_reduced
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp [modifiedStep]

/-- Changing only the noise to a nonzero value invalidates this solution. -/
theorem nonzero_noise_rejected :
    ¬ ReducedEquation 180 1 1 1 18 (9 / 10) (19 / 200) := by
  intro heq
  have hw := ((reducedEquation_iff 180 1 1 1 18 (9 / 10) (19 / 200)).mp heq).1
  norm_num at hw

theorem negative_branch_rejected (a c : ℝ) :
    ¬ ReducedEquation 180 1 1 0 a (-1) c := by
  simpa using negative_branch_impossible (by norm_num : (0 : ℝ) < 180)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) a c

theorem zero_momentum_variance_rejected (a b : ℝ) (ha : 0 ≤ a) :
    ¬ ReducedEquation 180 1 1 0 a b 0 :=
  zero_momentum_variance_impossible (by norm_num) (by norm_num) (by norm_num) ha

theorem zero_weight_variance_rejected (b c : ℝ) :
    ¬ ReducedEquation 180 1 1 0 0 b c :=
  zero_weight_variance_impossible (by norm_num) (by norm_num) (by norm_num)

/-- The leading-order algebra is satisfiable, but is not a solution with c=0. -/
theorem leadingOrder_example : LeadingOrderEquations (1 / 2) 1 1 1 1 := by
  norm_num [LeadingOrderEquations]

theorem leadingOrder_gain : (1 : ℝ) = 1 / Real.sqrt 1 :=
  leading_cross_gain (by norm_num) (by norm_num) (by norm_num) leadingOrder_example

theorem leadingOrder_not_full_zero_variance :
    ¬ ReducedEquation (1 / 2) 1 1 0 1 1 0 :=
  zero_momentum_variance_impossible (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/- Dependency reports for the principal declarations and examples. -/
#print axioms AdamW.BayesianReducedCovariance.reducedEquation_iff
#print axioms AdamW.BayesianReducedCovariance.positive_entries
#print axioms AdamW.BayesianReducedCovariance.cross_gain_enclosure
#print axioms AdamW.BayesianReducedCovariance.fixed_coefficient_error
#print axioms AdamW.BayesianReducedCovariance.modified_weight_error
#print axioms AdamW.BayesianReducedCovariance.combined_coefficient_square
#print axioms AdamW.BayesianReducedCovariance.combined_coefficient_eq
#print axioms AdamW.BayesianReducedCovariance.modified_weight_eq_full_reduced
#print axioms AdamW.BayesianReducedCovariance.leading_cross_gain
#print axioms AdamW.BayesianReducedCovariance.zero_momentum_variance_impossible
#print axioms smallVariance_reduced
#print axioms smallVariance_posSemidef
#print axioms smallVariance_fixed_update
#print axioms smallVariance_fixed_update_bound
#print axioms nonzero_noise_rejected
#print axioms negative_branch_rejected
#print axioms leadingOrder_not_full_zero_variance

end AdamW.BayesianReducedCovarianceChecks
