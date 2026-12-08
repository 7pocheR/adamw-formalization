import AdamW.BayesianL2
import AdamW.Optimizer

/-!
# Evaluation points in Gaussian filtering and an optimizer comparison

The Gaussian transition predicts the mean before the likelihood score is
evaluated. The statements here compare its actual posterior mean with the
expression that instead uses the same likelihood's score at the previous
mean. The discrepancy is derived from the existing measure, not postulated.

All quantities are exact real numbers. The covariance hypotheses are those
of the existing nondegenerate quadratic filtering theorem. No posterior
covariance is assumed equal to an optimizer preconditioner, and no score is
identified with an Adam moment array. The old-point expression in the general
theorem is not itself asserted to be Adam. The separate checks compare a
specified filter with the actual defined AdamW step on a quadratic loss.
These are diagnostic comparisons, not an identification of Adam with Bayesian
filtering, a native-execution result, or a performance comparison.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace AdamW.BayesianAdamComparison

open AdamW.Bayesian AdamW.BayesianL2

variable {n : ℕ}

/-- The score of the same quadratic at the predicted and previous means. -/
theorem score_after_decay (H : Matrix (Fin n) (Fin n) ℝ)
    (b m : Euclid n) (lam : ℝ) :
    matrixScore H b ((1 - lam) • m) =
      matrixScore H b m + lam • toEuclideanCLM (𝕜 := ℝ) H m := by
  simp only [matrixScore, map_sub, map_smul, sub_smul, one_smul]
  abel

/-- The actual posterior mean minus the expression using the old-point score.
The posterior covariance is computed from the predictive covariance and the
likelihood precision. It is not a supplied optimizer array. -/
theorem posterior_mean_old_score_difference (m : Euclid n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ)
    (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    (∫ x, x ∂transitionDecayPosterior m S Q H b lam) -
        ((1 - lam) • m +
          toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
            (matrixScore H b m)) =
      lam • toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) H m) := by
  rw [transitionDecayPosterior_mean m hS hQ hP hH b,
    score_after_decay H b m lam, map_add, map_smul]
  abel

/-- Exact agreement with the old-point expression holds precisely when the
derived discrepancy vanishes. This is not an optimizer equivalence premise. -/
theorem posterior_mean_eq_old_score_iff (m : Euclid n)
    {S Q H : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosSemidef) (hQ : Q.PosSemidef) (lam : ℝ)
    (hP : ((1 - lam) ^ 2 • S + Q).PosDef) (hH : H.PosSemidef) (b : Euclid n) :
    (∫ x, x ∂transitionDecayPosterior m S Q H b lam) =
        (1 - lam) • m +
          toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
            (matrixScore H b m) ↔
      lam • toEuclideanCLM (𝕜 := ℝ) ((((1 - lam) ^ 2 • S + Q)⁻¹ + H)⁻¹)
        (toEuclideanCLM (𝕜 := ℝ) H m) = 0 := by
  rw [← sub_eq_zero, posterior_mean_old_score_difference m hS hQ lam hP hH b]

end AdamW.BayesianAdamComparison
