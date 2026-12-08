import AdamW.BayesianQuadratic
import AdamW.Optimizer

/-!
# One-step Bayesian filtering and a supplied-gain fixed-point comparison

Aitchison (arXiv:1807.07540v1, §2.1.2, pp. 7–8) infers a weight `w` and an auxiliary
momentum `p` jointly. This module keeps four objects separate.

1. The actual filtering measure of `AdamW.Bayesian` at dimension two, with drift
   `F = [[1 - a, eta], [0, 1 - rho]]`, noise covariance `diag(etaW², rho²)` and
   likelihood precision `diag(h, 0)`, `0 ≤ h`. Both coordinates of its mean are derived
   from `matrixFilteringPosterior_eq_gaussian`, with the computed posterior covariance
   and the score at the predicted mean. The weight coordinate has a direct score term
   whose coefficient is positive; the term is nonzero exactly when the score is.
2. A modified affine mean step defined without a measure, with supplied gain entries
   `kww`, `kpw` and a fixed score parameter `gbar`. Choosing the actual covariance
   entries and score reproduces the posterior mean coordinates; arbitrary supplied
   gains are not thereby established as a covariance.
3. A fixed-normalizer momentum comparator. It is not `adamWStep`: it has no second
   moment, bias correction, epsilon or step counter, and its normalizer `D` is fixed.
4. `[[0, k], [k, c]]` is not positive semidefinite when `k ≠ 0`.

The source's Adam reduction takes a limit that removes weight decay and derives an
approximate cross gain from simplified covariance equations. Neither limit nor gain
derivation is proved here. Retaining `a` in the supplied-gain recurrence is a separate
algebraic extension. Its fixed-point comparison is not specific to those gains and does
not distinguish decoupled decay from rescaled L2 at the respective moment fixed points.
All arithmetic is exact real arithmetic. No statement concerns Algorithm 2, machine
execution, stochastic stationarity, covariance steady states, convergence or empirical performance.
See `docs/bayesian-adam-steady-state.md`.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open MeasureTheory ProbabilityTheory Matrix
open scoped RealInnerProductSpace MatrixOrder

namespace AdamW.BayesianAdamSteadyState

open AdamW.Bayesian

/-! ## 1. The actual filter for one weight and its momentum -/

/-- Drift `F = I - A`, `A = [[a, -eta], [0, rho]]` (Aitchison v1, Eqs. 15–16, with the
decay entry written as a free parameter `a`). Coordinate `0` is the weight, `1` the
momentum. -/
def drift (a eta rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![1 - a, eta; 0, 1 - rho]

/-- Transition noise covariance `diag(etaW², rho²)` (Eq. 16). -/
def noise (etaW rho : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![etaW ^ 2, rho ^ 2]

/-- Likelihood precision `diag(h, 0)`: the objective does not depend on the momentum
(Eq. 17). -/
def precision (h : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![h, 0]

/-- The existing actual filtering measure: Gaussian prediction through `drift`, then the
Bayes tilt by the quadratic log likelihood with curvature `precision h` and mode `b`. -/
def posterior (m : Euclid 2) (S : Matrix (Fin 2) (Fin 2) ℝ) (a eta rho etaW h : ℝ)
    (b : Euclid 2) : Measure (Euclid 2) :=
  matrixFilteringPosterior m S (drift a eta rho) (noise etaW rho) (precision h) b

/-- Predictive covariance `F S Fᵀ + Q`, computed from the model. -/
def predictiveCovariance (S : Matrix (Fin 2) (Fin 2) ℝ) (a eta rho etaW : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  drift a eta rho * S * (drift a eta rho).transpose + noise etaW rho

/-- Posterior covariance `((F S Fᵀ + Q)⁻¹ + H)⁻¹`, computed from the model, not supplied. -/
def posteriorCovariance (S : Matrix (Fin 2) (Fin 2) ℝ) (a eta rho etaW h : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  ((predictiveCovariance S a eta rho etaW)⁻¹ + precision h)⁻¹

/-- Weight coordinate of the likelihood score at the predicted mean. -/
def weightScore (m b : Euclid 2) (a eta h : ℝ) : ℝ :=
  h * (b 0 - ((1 - a) * m 0 + eta * m 1))

theorem noise_posSemidef (etaW rho : ℝ) : (noise etaW rho).PosSemidef := by
  unfold noise
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [sq_nonneg]

theorem noise_posDef {etaW rho : ℝ} (hw : etaW ≠ 0) (hr : rho ≠ 0) :
    (noise etaW rho).PosDef := by
  have h0 : 0 < etaW ^ 2 := sq_pos_of_ne_zero hw
  have h1 : 0 < rho ^ 2 := sq_pos_of_ne_zero hr
  unfold noise
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> simp [h0, h1, hw, hr]

theorem precision_posSemidef {h : ℝ} (hh : 0 ≤ h) : (precision h).PosSemidef := by
  unfold precision
  apply Matrix.PosSemidef.diagonal
  intro i
  fin_cases i <;> simp [hh]

theorem drift_mul_posSemidef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (a eta rho : ℝ) : (drift a eta rho * S * (drift a eta rho).transpose).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same (drift a eta rho)

/-- Nonzero transition noise discharges the predictive-definiteness hypothesis for every
positive-semidefinite prior covariance. The main theorems keep that hypothesis. -/
theorem predictiveCovariance_posDef {S : Matrix (Fin 2) (Fin 2) ℝ} (hS : S.PosSemidef)
    (a eta : ℝ) {rho etaW : ℝ} (hw : etaW ≠ 0) (hr : rho ≠ 0) :
    (predictiveCovariance S a eta rho etaW).PosDef :=
  Matrix.PosDef.posSemidef_add (drift_mul_posSemidef hS a eta rho) (noise_posDef hw hr)

theorem posteriorCovariance_posDef (S : Matrix (Fin 2) (Fin 2) ℝ) (a eta rho etaW : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (hP : (predictiveCovariance S a eta rho etaW).PosDef) :
    (posteriorCovariance S a eta rho etaW h).PosDef :=
  BayesianQuadratic.posterior_covariance_posDef hP (precision_posSemidef hh)

/-- Instance of `matrixFilteringPosterior_eq_gaussian`; prior-PSD and predictive-PosDef
are hypotheses, noise and precision semidefiniteness are proved. -/
theorem posterior_eq_gaussian (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) :
    posterior m S a eta rho etaW h b = multivariateGaussian
      (toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m +
        toEuclideanCLM (𝕜 := ℝ) (posteriorCovariance S a eta rho etaW h)
          (matrixScore (precision h) b (toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m)))
      (posteriorCovariance S a eta rho etaW h) :=
  matrixFilteringPosterior_eq_gaussian m hS (drift a eta rho) (noise_posSemidef etaW rho) hP
    (precision_posSemidef hh) b

theorem posterior_mean (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) :
    (∫ x, x ∂posterior m S a eta rho etaW h b) =
      toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m +
        toEuclideanCLM (𝕜 := ℝ) (posteriorCovariance S a eta rho etaW h)
          (matrixScore (precision h) b (toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m)) := by
  rw [posterior_eq_gaussian m hS a eta rho etaW hh hP b, integral_id_multivariateGaussian]

/-- The computed matrix is the actual covariance of the posterior measure. -/
theorem posterior_covariance (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) (i j : Fin 2) :
    cov[fun x => x i, fun x => x j; posterior m S a eta rho etaW h b] =
      posteriorCovariance S a eta rho etaW h i j := by
  rw [posterior_eq_gaussian m hS a eta rho etaW hh hP b]
  exact covariance_eval_multivariateGaussian
    (posteriorCovariance_posDef S a eta rho etaW hh hP).posSemidef i j

theorem toEuclideanCLM_apply_two (M : Matrix (Fin 2) (Fin 2) ℝ) (v : Euclid 2) (i : Fin 2) :
    toEuclideanCLM (𝕜 := ℝ) M v i = M i 0 * v 0 + M i 1 * v 1 := by
  change (M *ᵥ WithLp.ofLp v) i = _
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem drift_apply_weight (a eta rho : ℝ) (m : Euclid 2) :
    toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m 0 = (1 - a) * m 0 + eta * m 1 := by
  rw [toEuclideanCLM_apply_two]
  simp [drift]

theorem drift_apply_momentum (a eta rho : ℝ) (m : Euclid 2) :
    toEuclideanCLM (𝕜 := ℝ) (drift a eta rho) m 1 = (1 - rho) * m 1 := by
  rw [toEuclideanCLM_apply_two]
  simp [drift]

theorem score_weight (h : ℝ) (b x : Euclid 2) :
    matrixScore (precision h) b x 0 = h * (b 0 - x 0) := by
  rw [matrixScore, toEuclideanCLM_apply_two]
  simp [precision]

/-- The score has no momentum component (Eq. 17). -/
theorem score_momentum (h : ℝ) (b x : Euclid 2) :
    matrixScore (precision h) b x 1 = 0 := by
  rw [matrixScore, toEuclideanCLM_apply_two]
  simp [precision]

/-- Weight coordinate of the actual posterior mean: decay and coupling from the
prediction, plus a direct score term with the computed `(w, w)` covariance entry. -/
theorem posterior_mean_weight (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) :
    (∫ x, x ∂posterior m S a eta rho etaW h b) 0 =
      (1 - a) * m 0 + eta * m 1 +
        posteriorCovariance S a eta rho etaW h 0 0 * weightScore m b a eta h := by
  rw [posterior_mean m hS a eta rho etaW hh hP b, PiLp.add_apply,
    toEuclideanCLM_apply_two (posteriorCovariance S a eta rho etaW h), score_weight,
    score_momentum, drift_apply_weight, weightScore]
  ring

/-- Momentum coordinate of the actual posterior mean, with the computed `(p, w)` entry. -/
theorem posterior_mean_momentum (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) :
    (∫ x, x ∂posterior m S a eta rho etaW h b) 1 =
      (1 - rho) * m 1 +
        posteriorCovariance S a eta rho etaW h 1 0 * weightScore m b a eta h := by
  rw [posterior_mean m hS a eta rho etaW hh hP b, PiLp.add_apply,
    toEuclideanCLM_apply_two (posteriorCovariance S a eta rho etaW h), score_weight,
    score_momentum, drift_apply_momentum, drift_apply_weight, weightScore]
  ring

/-- The direct score coefficient is positive on this domain. -/
theorem posteriorCovariance_weight_pos (S : Matrix (Fin 2) (Fin 2) ℝ) (a eta rho etaW : ℝ)
    {h : ℝ} (hh : 0 ≤ h) (hP : (predictiveCovariance S a eta rho etaW).PosDef) :
    0 < posteriorCovariance S a eta rho etaW h 0 0 :=
  (posteriorCovariance_posDef S a eta rho etaW hh hP).diag_pos

/-- The direct score term is nonzero exactly when the score is nonzero. -/
theorem direct_score_term_ne_zero_iff (m b : Euclid 2) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) :
    posteriorCovariance S a eta rho etaW h 0 0 * weightScore m b a eta h ≠ 0 ↔
      weightScore m b a eta h ≠ 0 := by
  have hpos := posteriorCovariance_weight_pos S a eta rho etaW hh hP
  constructor
  · intro hne hz
    exact hne (by rw [hz, mul_zero])
  · intro hne
    exact mul_ne_zero hpos.ne' hne

/-- The actual posterior weight mean equals the score-free value `(1 - a) w + eta p`
exactly when the score at the predicted mean is zero. -/
theorem posterior_mean_weight_eq_scoreFree_iff (m : Euclid 2) {S : Matrix (Fin 2) (Fin 2) ℝ}
    (hS : S.PosSemidef) (a eta rho etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) (b : Euclid 2) :
    (∫ x, x ∂posterior m S a eta rho etaW h b) 0 = (1 - a) * m 0 + eta * m 1 ↔
      weightScore m b a eta h = 0 := by
  rw [posterior_mean_weight m hS a eta rho etaW hh hP b]
  have hpos := posteriorCovariance_weight_pos S a eta rho etaW hh hP
  constructor
  · intro heq
    have h0 : posteriorCovariance S a eta rho etaW h 0 0 * weightScore m b a eta h = 0 := by
      linarith
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact absurd h1 hpos.ne'
    · exact h1
  · intro hz
    rw [hz, mul_zero, add_zero]

/-! ## 2. The affine step defined with supplied gains -/

/-- `(w, p) ↦ ((1 - a) w + eta p + kww gbar, (1 - rho) p + kpw gbar)` with supplied gain
entries `kww`, `kpw` and a fixed score parameter `gbar`. -/
def modifiedStep (a eta rho kww kpw gbar : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((1 - a) * z.1 + eta * z.2 + kww * gbar, (1 - rho) * z.2 + kpw * gbar)

theorem modifiedStep_momentum_fixed_iff (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0)
    (kww kpw gbar w p : ℝ) :
    (modifiedStep a eta rho kww kpw gbar (w, p)).2 = p ↔ p = kpw * gbar / rho := by
  simp only [modifiedStep]
  rw [eq_div_iff hr]
  constructor <;> intro hfix <;> linarith

theorem modifiedStep_momentum_unique (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0)
    (kww kpw gbar w : ℝ) :
    ∃! p : ℝ, (modifiedStep a eta rho kww kpw gbar (w, p)).2 = p :=
  ⟨kpw * gbar / rho, (modifiedStep_momentum_fixed_iff a eta hr kww kpw gbar w _).mpr rfl,
    fun p hp => (modifiedStep_momentum_fixed_iff a eta hr kww kpw gbar w p).mp hp⟩

/-- Weight map at the momentum fixed point. With the score parameter held fixed,
the direct decay factor is gain-independent by definition of this recurrence. -/
theorem modifiedStep_weight_at_fixed (a eta rho kww kpw gbar w : ℝ) :
    (modifiedStep a eta rho kww kpw gbar (w, kpw * gbar / rho)).1 =
      (1 - a) * w + (eta * kpw / rho + kww) * gbar := by
  simp only [modifiedStep]
  ring

theorem modifiedStep_at_fixed (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0) (kww kpw gbar w : ℝ) :
    modifiedStep a eta rho kww kpw gbar (w, kpw * gbar / rho) =
      ((1 - a) * w + (eta * kpw / rho + kww) * gbar, kpw * gbar / rho) :=
  Prod.ext (modifiedStep_weight_at_fixed a eta rho kww kpw gbar w)
    ((modifiedStep_momentum_fixed_iff a eta hr kww kpw gbar w _).mpr rfl)

/-- Under `kpw = rho / s` the fixed point `kpw * gbar / rho` is `gbar / s`. -/
theorem substituted_fixed_point {rho : ℝ} (hr : rho ≠ 0) (s gbar : ℝ) :
    rho / s * gbar / rho = gbar / s := by
  rw [div_eq_iff hr]
  ring

/-- Explicit substitution `kww = 0`, `kpw = rho / s`: at any momentum fixed point the
weight map is `(1 - a) w + eta * gbar / s`. The fixed-point condition is the hypothesis. -/
theorem substituted_weight_at_fixed (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0) (s gbar w p : ℝ)
    (hp : (modifiedStep a eta rho 0 (rho / s) gbar (w, p)).2 = p) :
    (modifiedStep a eta rho 0 (rho / s) gbar (w, p)).1 = (1 - a) * w + eta * gbar / s := by
  have hp' : p = gbar / s :=
    ((modifiedStep_momentum_fixed_iff a eta hr 0 (rho / s) gbar w p).mp hp).trans
      (substituted_fixed_point hr s gbar)
  subst hp'
  simp only [modifiedStep]
  ring

/-- The normalizer may be written `s = √e2` for a supplied positive parameter `e2`.
This is not Algorithm 2's adaptive, bias-corrected denominator. -/
theorem sqrt_normalizer_pos {e2 : ℝ} (he : 0 < e2) : 0 < Real.sqrt e2 :=
  Real.sqrt_pos.mpr he

/-! ## 3. A fixed-normalizer momentum comparator (not `adamWStep`) -/

/-- Parameter and first-moment arrays of the comparator. -/
structure ComparatorState (n : ℕ) where
  param : Vec n
  moment : Vec n

/-- `m' = beta m + (1 - beta) d`, `θ' = (1 - c lam) θ - c alpha m' / D`, with a fixed
supplied normalizer `D` and schedule multiplier `c`. No second moment, bias correction,
epsilon or step counter; this is not Algorithm 2. -/
def comparatorStep {n : ℕ} (beta c lam alpha D : ℝ) (st : ComparatorState n) (d : Vec n) :
    ComparatorState n :=
  ⟨fun i => (1 - c * lam) * st.param i -
      c * alpha * firstMomentUpdate beta st.moment d i / D,
    firstMomentUpdate beta st.moment d⟩

theorem comparatorStep_moment {n : ℕ} (beta c lam alpha D : ℝ) (st : ComparatorState n)
    (d : Vec n) :
    (comparatorStep beta c lam alpha D st d).moment = firstMomentUpdate beta st.moment d :=
  rfl

theorem comparatorStep_param {n : ℕ} (beta c lam alpha D : ℝ) (st : ComparatorState n)
    (d : Vec n) (i : Fin n) :
    (comparatorStep beta c lam alpha D st d).param i =
      (1 - c * lam) * st.param i - c * alpha * firstMomentUpdate beta st.moment d i / D :=
  rfl

theorem firstMomentUpdate_self {n : ℕ} (beta : ℝ) (d : Vec n) :
    firstMomentUpdate beta d d = d := by
  funext i
  simp only [firstMomentUpdate]
  ring

/-- For `beta ≠ 1` the moment's unique fixed point is the input `d`. -/
theorem firstMomentUpdate_fixed_iff {n : ℕ} {beta : ℝ} (hb : beta ≠ 1) (m d : Vec n) :
    firstMomentUpdate beta m d = m ↔ m = d := by
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    simp only [firstMomentUpdate] at hi
    have h1 : (1 - beta) * (m i - d i) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h2 | h2
    · exact absurd (by linarith : beta = 1) hb
    · linarith
  · intro h
    rw [h]
    exact firstMomentUpdate_self beta d

/-- Fixed-point parameter map of the comparator. -/
theorem comparator_param_at_fixed {n : ℕ} {beta : ℝ} (hb : beta ≠ 1) (c lam alpha D : ℝ)
    (st : ComparatorState n) (d : Vec n)
    (hfix : (comparatorStep beta c lam alpha D st d).moment = st.moment) (i : Fin n) :
    (comparatorStep beta c lam alpha D st d).param i =
      (1 - c * lam) * st.param i - c * alpha / D * d i := by
  rw [comparatorStep_moment] at hfix
  have hm : st.moment = d := (firstMomentUpdate_fixed_iff hb st.moment d).mp hfix
  rw [comparatorStep_param, hm, firstMomentUpdate_self]
  ring

/-- Sufficient matching: with `d i = -gbar`, `c lam = a` and `c alpha / D = eta / s`, the
comparator's fixed-point parameter update agrees with the substituted modified weight map
at its momentum fixed point. No converse and no relation between `beta` and `rho`. -/
theorem comparator_agrees_with_substituted {n : ℕ} (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0)
    (s gbar : ℝ) {beta : ℝ} (hb : beta ≠ 1) {c lam alpha D : ℝ}
    (hdecay : c * lam = a) (hscale : c * alpha / D = eta / s)
    (st : ComparatorState n) (d : Vec n) (i : Fin n) (hd : d i = -gbar)
    (hfixC : (comparatorStep beta c lam alpha D st d).moment = st.moment) (p : ℝ)
    (hfixB : (modifiedStep a eta rho 0 (rho / s) gbar (st.param i, p)).2 = p) :
    (comparatorStep beta c lam alpha D st d).param i =
      (modifiedStep a eta rho 0 (rho / s) gbar (st.param i, p)).1 := by
  rw [comparator_param_at_fixed hb c lam alpha D st d hfixC i,
    substituted_weight_at_fixed a eta hr s gbar (st.param i) p hfixB, hd]
  linear_combination (-st.param i) * hdecay + gbar * hscale

/-! ## 4. The substituted gain is not a covariance matrix -/

/-- `[[0, k], [k, c]]` is not positive semidefinite when `k ≠ 0`, for every `c`. -/
theorem zero_corner_not_posSemidef {k : ℝ} (hk : k ≠ 0) (c : ℝ) :
    ¬ (!![0, k; k, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  intro hpsd
  have hdet := hpsd.det_nonneg
  rw [Matrix.det_fin_two_of] at hdet
  have hk2 : 0 < k * k := mul_self_pos.mpr hk
  linarith

/-- Instance `k = rho / s`, with the nonzero assumptions explicit. -/
theorem substitutedGain_not_posSemidef {rho s : ℝ} (hr : rho ≠ 0) (hs : s ≠ 0) (c : ℝ) :
    ¬ (!![0, rho / s; rho / s, c] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  zero_corner_not_posSemidef (div_ne_zero hr hs) c

/-- Hence the actual posterior covariance never equals the substituted gain matrix. -/
theorem posteriorCovariance_ne_substitutedGain (S : Matrix (Fin 2) (Fin 2) ℝ)
    (a eta : ℝ) {rho : ℝ} (hr : rho ≠ 0) (etaW : ℝ) {h : ℝ} (hh : 0 ≤ h)
    (hP : (predictiveCovariance S a eta rho etaW).PosDef) {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    posteriorCovariance S a eta rho etaW h ≠ !![0, rho / s; rho / s, c] := by
  intro heq
  apply substitutedGain_not_posSemidef hr hs c
  rw [← heq]
  exact (posteriorCovariance_posDef S a eta rho etaW hh hP).posSemidef

end AdamW.BayesianAdamSteadyState
