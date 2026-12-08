import AdamW.ShrinkageMonotonicity

/-!
# Current L2 contribution of the coupled Adam step at arbitrary states, and run accumulators

Source statements in arXiv:1711.05101v3 (`iclr2019_crc.tex`). Line 164: with adaptive
gradients, L2 regularization leads to weights with large historic parameter and/or gradient
amplitudes being regularized less than they would be when using weight decay. Line 379: with
L2 regularization the gradient of the loss and the gradient of the regularizer are normalized
by their typical (summed) magnitudes, so that weights with large typical gradient magnitude
`s` are regularized by a smaller relative amount than other weights. Line 380: decoupled
weight decay regularizes all weights with the same rate `λ`. Algorithm 2 (lines 290-301):
the summed vector `g_t + λ θ_{t-1}` enters both moments.

One coupled step. For a state with step `t`, parameter `θ`, moments `m`, `v` and supplied
vector `g`, the existing `adamL2Step` forms the new first moment
`β₁ m_i + (1 - β₁) (g_i + λ θ_i)`, divides it by the bias denominator `1 - β₁^(t+1)`, and
divides the result by `√v̂_i + ε`, where `v̂_i` is the updated and bias-corrected second
moment `(β₂ v_i + (1 - β₂) (g_i + λ θ_i)²) / (1 - β₂^(t+1))` (`correctedSecondMoment`).
Since the parameter decrease is linear in the new first moment over this one denominator,
it splits exactly into the share of `β₁ m_i + (1 - β₁) g_i` and the current L2 share
`κ θ_i`, where `κ = currentL2Coeff c η t v̂_i`. The denominator is the actual one of the
step: `v̂_i` contains `(g_i + λ θ_i)²`, so it is not a preconditioner fixed independently of
the regularization term.

Runs. Along `AdamSourcePaper.paperRun` with the coupled branch, a constant `β` turns each
moment recurrence into the exponentially weighted sum `expWeightedSum`, with weights
`(1 - β) β^(N-1-k)`. The second moment is the weighted sum of the squared summed inputs
`g_k + λ_k θ_k` (`runSummed`); the first moment splits into the weighted supplied vectors
and the weighted L2 terms.

Difference from the step without regularization. In the decoupled branch the moments do not
depend on `λ`, so the step without decay exceeds the step with decay by `η λ θ_i`. For the
coupled first step from the initial state with a supplied vector `g` whose sign does not
oppose `λ θ_i`, the step without regularization exceeds the coupled step by
`η α ε λ θ_i / ((|g_i| + ε)(|g_i| + |λ θ_i| + ε))`. This difference is a quantity distinct
from the coefficient `κ` and from the signed relative decrease.

All statements are exact-real identities and inequalities about the existing recurrence.
The coefficient `κ` multiplies the current parameter in one step. It equals the signed
relative decrease of the parameter only when the other share vanishes, it does not by itself
order the magnitudes after the step, and it is not the difference between runs with and
without regularization. No statement about magnitude changes over several steps,
floating-point execution, the released source or empirical effects is made here.
-/

noncomputable section

namespace AdamW.ShrinkageHistory

open AdamSourcePaper
open scoped BigOperators

variable {n : ℕ}

/-! ## One coupled step at an arbitrary state -/

/-- The coupled step advances the counter by one. -/
theorem adamL2Step_step (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) :
    (adamL2Step c η s g).step = s.step + 1 := rfl

/-- The new first moment accumulates the summed vector `g i + λ θ i`. -/
theorem adamL2Step_firstMoment (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) :
    (adamL2Step c η s g).firstMoment i =
      c.beta1 * s.firstMoment i + (1 - c.beta1) * (g i + c.regularization * s.param i) :=
  rfl

/-- The new second moment accumulates the square of the same summed vector. -/
theorem adamL2Step_secondMoment (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) :
    (adamL2Step c η s g).secondMoment i =
      c.beta2 * s.secondMoment i + (1 - c.beta2) * (g i + c.regularization * s.param i) ^ 2 :=
  rfl

/-- The new parameter of the coupled step; the coupled branch adds no decoupled term. -/
theorem adamL2Step_param (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) (i : Fin n) :
    (adamL2Step c η s g).param i =
      s.param i - η * adamDirection c (s.step + 1) (adamL2Step c η s g).firstMoment
        (adamL2Step c η s g).secondMoment i := by
  have h : (adamL2Step c η s g).param i =
      s.param i - η * (adamDirection c (s.step + 1) (adamL2Step c η s g).firstMoment
        (adamL2Step c η s g).secondMoment i + 0) := rfl
  rw [h, add_zero]

/-- The updated and bias-corrected second moment of the coupled step at coordinate `i`: the
quantity under the square root in the denominator of that step. -/
def correctedSecondMoment (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) : ℝ :=
  biasCorrect c.beta2 (s.step + 1) (adamL2Step c η s g).secondMoment i

/-- The corrected second moment contains the square of the current summed vector, including
the current regularization term `λ θ i`. -/
theorem correctedSecondMoment_eq (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) :
    correctedSecondMoment c η s g i =
      (c.beta2 * s.secondMoment i + (1 - c.beta2) * (g i + c.regularization * s.param i) ^ 2) /
        (1 - c.beta2 ^ (s.step + 1)) :=
  rfl

/-- Nonnegative for a nonnegative stored second moment and `0 ≤ β₂ < 1`. -/
theorem correctedSecondMoment_nonneg (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) (hβ0 : 0 ≤ c.beta2) (hβ1 : c.beta2 < 1) (hv : 0 ≤ s.secondMoment i) :
    0 ≤ correctedSecondMoment c η s g i := by
  rw [correctedSecondMoment_eq]
  apply div_nonneg
  · exact add_nonneg (mul_nonneg hβ0 hv) (mul_nonneg (sub_nonneg.mpr hβ1.le) (sq_nonneg _))
  · exact (bias_denominator_pos c.beta2 hβ0 hβ1 s.step).le

/-- Numerator of the current L2 coefficient for old step `t`: `η α` times the weight
`(1 - β₁) λ` of the current regularization term in the new first moment, divided by the
first-moment bias denominator `1 - β₁^(t+1)`. -/
def currentL2Numerator (c : AdamConfig) (η : ℝ) (t : ℕ) : ℝ :=
  η * c.learningRate * ((1 - c.beta1) * c.regularization / (1 - c.beta1 ^ (t + 1)))

/-- Current L2 coefficient for old step `t`, as a function of the corrected second moment
`w` of the step. -/
def currentL2Coeff (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ) : ℝ :=
  currentL2Numerator c η t / (Real.sqrt w + c.epsilon)

/-- Parameter decrease produced by an amount `x` of the new first moment, for old step `t`
and corrected second moment `w`. It is linear in `x`. -/
def momentShare (c : AdamConfig) (η : ℝ) (t : ℕ) (w x : ℝ) : ℝ :=
  η * (c.learningRate * (x / (1 - c.beta1 ^ (t + 1))) / (Real.sqrt w + c.epsilon))

theorem momentShare_add (c : AdamConfig) (η : ℝ) (t : ℕ) (w x y : ℝ) :
    momentShare c η t w (x + y) = momentShare c η t w x + momentShare c η t w y := by
  unfold momentShare
  ring

theorem momentShare_zero (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ) :
    momentShare c η t w 0 = 0 := by
  unfold momentShare
  ring

/-- The share of the current regularization amount `(1 - β₁) λ θ` is `κ θ`. -/
theorem momentShare_current (c : AdamConfig) (η : ℝ) (t : ℕ) (w θ : ℝ) :
    momentShare c η t w ((1 - c.beta1) * (c.regularization * θ)) =
      currentL2Coeff c η t w * θ := by
  unfold momentShare currentL2Coeff currentL2Numerator
  ring

/-- The parameter decrease of the coupled step is the share of the whole new first moment,
with the step's own corrected second moment. -/
theorem adamL2Step_decrease (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) :
    s.param i - (adamL2Step c η s g).param i =
      momentShare c η s.step (correctedSecondMoment c η s g i)
        ((adamL2Step c η s g).firstMoment i) := by
  rw [adamL2Step_param]
  unfold momentShare correctedSecondMoment adamDirection biasCorrect
  ring

/-- Exact decomposition of the coupled step at an arbitrary state and supplied vector: the
share of the stored first moment and the supplied vector, and the current L2 share
`κ θ i`, both over the step's actual denominator. No hypothesis is needed. -/
theorem adamL2Step_param_decomposition (c : AdamConfig) (η : ℝ) (s : AdamState n)
    (g : Vec n) (i : Fin n) :
    (adamL2Step c η s g).param i =
      s.param i -
        momentShare c η s.step (correctedSecondMoment c η s g i)
          (c.beta1 * s.firstMoment i + (1 - c.beta1) * g i) -
        currentL2Coeff c η s.step (correctedSecondMoment c η s g i) * s.param i := by
  have h := adamL2Step_decrease c η s g i
  rw [adamL2Step_firstMoment] at h
  have hsplit : c.beta1 * s.firstMoment i + (1 - c.beta1) * (g i + c.regularization * s.param i) =
      (c.beta1 * s.firstMoment i + (1 - c.beta1) * g i) +
        (1 - c.beta1) * (c.regularization * s.param i) := by
    ring
  rw [hsplit, momentShare_add, momentShare_current] at h
  linarith

/-- When the stored first moment and the supplied vector contribute nothing to the new first
moment (for example `β₁ = 0` and `g i = 0`), the step multiplies the parameter by
`1 - κ`. -/
theorem adamL2Step_param_of_bracket_zero (c : AdamConfig) (η : ℝ) (s : AdamState n)
    (g : Vec n) (i : Fin n) (h0 : c.beta1 * s.firstMoment i + (1 - c.beta1) * g i = 0) :
    (adamL2Step c η s g).param i =
      (1 - currentL2Coeff c η s.step (correctedSecondMoment c η s g i)) * s.param i := by
  rw [adamL2Step_param_decomposition, h0, momentShare_zero]
  ring

/-- Under the same condition and for a nonzero parameter, the signed relative decrease of the
step is the current L2 coefficient. -/
theorem adamL2Step_relative_decrease (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) (h0 : c.beta1 * s.firstMoment i + (1 - c.beta1) * g i = 0)
    (hθ : s.param i ≠ 0) :
    (s.param i - (adamL2Step c η s g).param i) / s.param i =
      currentL2Coeff c η s.step (correctedSecondMoment c η s g i) := by
  rw [adamL2Step_param_of_bracket_zero c η s g i h0]
  rw [show s.param i -
      (1 - currentL2Coeff c η s.step (correctedSecondMoment c η s g i)) * s.param i =
      currentL2Coeff c η s.step (correctedSecondMoment c η s g i) * s.param i by ring]
  rw [mul_div_assoc, div_self hθ, mul_one]

/-- Under the same condition, the change of magnitude is `(|1 - κ| - 1) |θ i|`: the
magnitude does not increase for `0 ≤ κ ≤ 2` and, for `θ i ≠ 0`, increases for `κ > 2` or
`κ < 0`. -/
theorem adamL2Step_magnitude_change (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) (h0 : c.beta1 * s.firstMoment i + (1 - c.beta1) * g i = 0) :
    |(adamL2Step c η s g).param i| - |s.param i| =
      (|1 - currentL2Coeff c η s.step (correctedSecondMoment c η s g i)| - 1) * |s.param i| := by
  rw [adamL2Step_param_of_bracket_zero c η s g i h0, abs_mul]
  ring

/-! ## Sign, positivity and order of the current L2 coefficient -/

theorem currentL2Numerator_nonneg (c : AdamConfig) (η : ℝ) (t : ℕ) (hη : 0 ≤ η)
    (hα : 0 ≤ c.learningRate) (hlam : 0 ≤ c.regularization) (hβ0 : 0 ≤ c.beta1)
    (hβ1 : c.beta1 < 1) :
    0 ≤ currentL2Numerator c η t := by
  unfold currentL2Numerator
  exact mul_nonneg (mul_nonneg hη hα)
    (div_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) hlam)
      (bias_denominator_pos c.beta1 hβ0 hβ1 t).le)

theorem currentL2Numerator_pos (c : AdamConfig) (η : ℝ) (t : ℕ) (hη : 0 < η)
    (hα : 0 < c.learningRate) (hlam : 0 < c.regularization) (hβ0 : 0 ≤ c.beta1)
    (hβ1 : c.beta1 < 1) :
    0 < currentL2Numerator c η t := by
  unfold currentL2Numerator
  exact mul_pos (mul_pos hη hα)
    (div_pos (mul_pos (sub_pos.mpr hβ1) hlam) (bias_denominator_pos c.beta1 hβ0 hβ1 t))

/-- Positive for positive `η`, `α`, `λ`, `ε` and `0 ≤ β₁ < 1`, at every corrected second
moment. -/
theorem currentL2Coeff_pos (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ) (hη : 0 < η)
    (hα : 0 < c.learningRate) (hlam : 0 < c.regularization) (hβ0 : 0 ≤ c.beta1)
    (hβ1 : c.beta1 < 1) (hε : 0 < c.epsilon) :
    0 < currentL2Coeff c η t w :=
  div_pos (currentL2Numerator_pos c η t hη hα hlam hβ0 hβ1)
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w) hε)

/-- Nonincreasing in the corrected second moment, for a nonnegative numerator and positive
`ε`. -/
theorem currentL2Coeff_anti (c : AdamConfig) (η : ℝ) (t : ℕ)
    (hN : 0 ≤ currentL2Numerator c η t) (hε : 0 < c.epsilon) {w₁ w₂ : ℝ} (h : w₁ ≤ w₂) :
    currentL2Coeff c η t w₂ ≤ currentL2Coeff c η t w₁ := by
  unfold currentL2Coeff
  have hs := Real.sqrt_le_sqrt h
  exact div_le_div_of_nonneg_left hN (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w₁) hε)
    (by linarith)

/-- Strictly decreasing between ordered nonnegative corrected second moments, for a positive
numerator and positive `ε`. -/
theorem currentL2Coeff_strictAnti (c : AdamConfig) (η : ℝ) (t : ℕ)
    (hN : 0 < currentL2Numerator c η t) (hε : 0 < c.epsilon) {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁)
    (h : w₁ < w₂) :
    currentL2Coeff c η t w₂ < currentL2Coeff c η t w₁ := by
  unfold currentL2Coeff
  have hs := Real.sqrt_lt_sqrt hw₁ h
  exact div_lt_div_of_pos_left hN (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w₁) hε)
    (by linarith)

/-- Within one step, two coordinates whose stored first moment and supplied vector contribute
nothing: the coordinate with the larger corrected second moment has a signed relative
decrease no larger than the other. -/
theorem adamL2Step_relative_decrease_anti (c : AdamConfig) (η : ℝ) (s : AdamState n)
    (g : Vec n) {i j : Fin n} (hi0 : c.beta1 * s.firstMoment i + (1 - c.beta1) * g i = 0)
    (hj0 : c.beta1 * s.firstMoment j + (1 - c.beta1) * g j = 0) (hθi : s.param i ≠ 0)
    (hθj : s.param j ≠ 0) (hN : 0 ≤ currentL2Numerator c η s.step) (hε : 0 < c.epsilon)
    (hw : correctedSecondMoment c η s g i ≤ correctedSecondMoment c η s g j) :
    (s.param j - (adamL2Step c η s g).param j) / s.param j ≤
      (s.param i - (adamL2Step c η s g).param i) / s.param i := by
  rw [adamL2Step_relative_decrease c η s g j hj0 hθj,
    adamL2Step_relative_decrease c η s g i hi0 hθi]
  exact currentL2Coeff_anti c η s.step hN hε hw

/-- The strict form, for a positive numerator and nonnegative corrected second moments. -/
theorem adamL2Step_relative_decrease_strictAnti (c : AdamConfig) (η : ℝ) (s : AdamState n)
    (g : Vec n) {i j : Fin n} (hi0 : c.beta1 * s.firstMoment i + (1 - c.beta1) * g i = 0)
    (hj0 : c.beta1 * s.firstMoment j + (1 - c.beta1) * g j = 0) (hθi : s.param i ≠ 0)
    (hθj : s.param j ≠ 0) (hN : 0 < currentL2Numerator c η s.step) (hε : 0 < c.epsilon)
    (hwi : 0 ≤ correctedSecondMoment c η s g i)
    (hw : correctedSecondMoment c η s g i < correctedSecondMoment c η s g j) :
    (s.param j - (adamL2Step c η s g).param j) / s.param j <
      (s.param i - (adamL2Step c η s g).param i) / s.param i := by
  rw [adamL2Step_relative_decrease c η s g j hj0 hθj,
    adamL2Step_relative_decrease c η s g i hi0 hθi]
  exact currentL2Coeff_strictAnti c η s.step hN hε hwi hw

/-- From the initial state with the zero supplied vector, the current L2 coefficient is the
first-step coefficient `ShrinkageMonotonicity.firstStepL2Coeff`. -/
theorem currentL2Coeff_first_step (c : AdamConfig) (η : ℝ) (θ : Vec n) (hβ1 : c.beta1 < 1)
    (hβ2 : c.beta2 < 1) (i : Fin n) :
    currentL2Coeff c η (initialAdamState θ).step
        (correctedSecondMoment c η (initialAdamState θ) (fun _ => 0) i) =
      ShrinkageMonotonicity.firstStepL2Coeff c η (θ i) := by
  have hsq := (ShrinkageMonotonicity.adamL2_first_step_zero_input_moments c η θ hβ1 hβ2 i).2.2.2.2
  have hb1 : 1 - c.beta1 ≠ 0 := ne_of_gt (sub_pos.mpr hβ1)
  unfold currentL2Coeff currentL2Numerator correctedSecondMoment
    ShrinkageMonotonicity.firstStepL2Coeff
  rw [show (initialAdamState θ).step + 1 = 1 from rfl, hsq, pow_one,
    mul_div_cancel_left₀ c.regularization hb1]

/-! ## Comparison with a decoupled coefficient -/

/-- Step-dependent factor `α (1 - β₁) / (1 - β₁^(t+1))` of the comparison with decoupled
decay. -/
def decoupledThreshold (c : AdamConfig) (t : ℕ) : ℝ :=
  c.learningRate * ((1 - c.beta1) / (1 - c.beta1 ^ (t + 1)))

/-- The current L2 coefficient is the decoupled coefficient `η λ` of the same configuration
and multiplier, times `decoupledThreshold c t / (√w + ε)`. No hypothesis is needed. -/
theorem currentL2Coeff_eq_decoupled_mul (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ) :
    currentL2Coeff c η t w =
      η * c.regularization * (decoupledThreshold c t / (Real.sqrt w + c.epsilon)) := by
  unfold currentL2Coeff currentL2Numerator decoupledThreshold
  ring

/-- Comparison with an arbitrary decoupled coefficient `d`, for positive `ε`. -/
theorem currentL2Coeff_lt_iff (c : AdamConfig) (η : ℝ) (t : ℕ) (w d : ℝ)
    (hε : 0 < c.epsilon) :
    currentL2Coeff c η t w < d ↔ currentL2Numerator c η t < d * (Real.sqrt w + c.epsilon) := by
  unfold currentL2Coeff
  exact div_lt_iff₀ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w) hε)

/-- The reverse strict comparison with `d`. -/
theorem lt_currentL2Coeff_iff (c : AdamConfig) (η : ℝ) (t : ℕ) (w d : ℝ)
    (hε : 0 < c.epsilon) :
    d < currentL2Coeff c η t w ↔ d * (Real.sqrt w + c.epsilon) < currentL2Numerator c η t := by
  unfold currentL2Coeff
  exact lt_div_iff₀ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w) hε)

/-- Algorithm 2's convention, the same `λ` in both branches: the current L2 coefficient is
below `η λ` exactly when the step-dependent threshold is below `√w + ε`. -/
theorem currentL2Coeff_lt_decoupled_iff (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ)
    (hη : 0 < η) (hlam : 0 < c.regularization) (hε : 0 < c.epsilon) :
    currentL2Coeff c η t w < η * c.regularization ↔
      decoupledThreshold c t < Real.sqrt w + c.epsilon := by
  have hD : 0 < Real.sqrt w + c.epsilon := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w) hε
  rw [currentL2Coeff_eq_decoupled_mul, mul_lt_iff_lt_one_right (mul_pos hη hlam),
    div_lt_iff₀ hD, one_mul]

/-- Same convention: the current L2 coefficient exceeds `η λ` exactly when `√w + ε` is below
the step-dependent threshold. -/
theorem decoupled_lt_currentL2Coeff_iff (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ)
    (hη : 0 < η) (hlam : 0 < c.regularization) (hε : 0 < c.epsilon) :
    η * c.regularization < currentL2Coeff c η t w ↔
      Real.sqrt w + c.epsilon < decoupledThreshold c t := by
  have hD : 0 < Real.sqrt w + c.epsilon := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg w) hε
  rw [currentL2Coeff_eq_decoupled_mul, lt_mul_iff_one_lt_right (mul_pos hη hlam),
    lt_div_iff₀ hD, one_mul]

/-- Ratio of an arbitrary decoupled coefficient `d` to the current L2 coefficient. -/
theorem div_currentL2Coeff (c : AdamConfig) (η : ℝ) (t : ℕ) (w d : ℝ) :
    d / currentL2Coeff c η t w = d * (Real.sqrt w + c.epsilon) / currentL2Numerator c η t := by
  unfold currentL2Coeff
  exact div_div_eq_mul_div d _ _

/-- Ratio of the same-`λ` decoupled coefficient to the current L2 coefficient. -/
theorem decoupled_div_currentL2Coeff (c : AdamConfig) (η : ℝ) (t : ℕ) (w : ℝ)
    (hηlam : η * c.regularization ≠ 0) :
    η * c.regularization / currentL2Coeff c η t w =
      (Real.sqrt w + c.epsilon) / decoupledThreshold c t := by
  rw [currentL2Coeff_eq_decoupled_mul, div_mul_cancel_left₀ hηlam, inv_div]

/-- The ratio of the same-`λ` decoupled coefficient to the current L2 coefficient increases
strictly with the corrected second moment when the threshold is positive. -/
theorem decoupled_div_currentL2Coeff_strictMono (c : AdamConfig) (η : ℝ) (t : ℕ)
    (hηlam : η * c.regularization ≠ 0) (hthr : 0 < decoupledThreshold c t) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (h : w₁ < w₂) :
    η * c.regularization / currentL2Coeff c η t w₁ <
      η * c.regularization / currentL2Coeff c η t w₂ := by
  rw [decoupled_div_currentL2Coeff c η t w₁ hηlam, decoupled_div_currentL2Coeff c η t w₂ hηlam]
  have hs := Real.sqrt_lt_sqrt hw₁ h
  exact div_lt_div_of_pos_right (by linarith) hthr

/-- At the first step the threshold is the base learning rate. -/
theorem decoupledThreshold_zero (c : AdamConfig) (hβ : c.beta1 ≠ 1) :
    decoupledThreshold c 0 = c.learningRate := by
  have hb : 1 - c.beta1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hβ)
  unfold decoupledThreshold
  rw [zero_add, pow_one, div_self hb, mul_one]

/-- The threshold never exceeds the base learning rate. -/
theorem decoupledThreshold_le (c : AdamConfig) (t : ℕ) (hα : 0 ≤ c.learningRate)
    (hβ0 : 0 ≤ c.beta1) (hβ1 : c.beta1 < 1) :
    decoupledThreshold c t ≤ c.learningRate := by
  unfold decoupledThreshold
  have hB := bias_denominator_pos c.beta1 hβ0 hβ1 t
  have hpow : c.beta1 ^ (t + 1) ≤ c.beta1 := pow_le_of_le_one hβ0 hβ1.le (by omega)
  have hfrac : (1 - c.beta1) / (1 - c.beta1 ^ (t + 1)) ≤ 1 :=
    (div_le_one hB).mpr (by linarith)
  calc c.learningRate * ((1 - c.beta1) / (1 - c.beta1 ^ (t + 1)))
      ≤ c.learningRate * 1 := mul_le_mul_of_nonneg_left hfrac hα
    _ = c.learningRate := mul_one _

/-- The threshold is at least `α (1 - β₁)`. -/
theorem le_decoupledThreshold (c : AdamConfig) (t : ℕ) (hα : 0 ≤ c.learningRate)
    (hβ0 : 0 ≤ c.beta1) (hβ1 : c.beta1 < 1) :
    c.learningRate * (1 - c.beta1) ≤ decoupledThreshold c t := by
  unfold decoupledThreshold
  have hB := bias_denominator_pos c.beta1 hβ0 hβ1 t
  have hB1 : 1 - c.beta1 ^ (t + 1) ≤ 1 := by
    have := pow_nonneg hβ0 (t + 1)
    linarith
  exact mul_le_mul_of_nonneg_left (le_div_self (sub_nonneg.mpr hβ1.le) hB hB1) hα

/-- The threshold is nonincreasing in the step. -/
theorem decoupledThreshold_antitone (c : AdamConfig) (hα : 0 ≤ c.learningRate)
    (hβ0 : 0 ≤ c.beta1) (hβ1 : c.beta1 < 1) :
    Antitone (decoupledThreshold c) := by
  apply antitone_nat_of_succ_le
  intro t
  unfold decoupledThreshold
  refine mul_le_mul_of_nonneg_left ?_ hα
  have hB := bias_denominator_pos c.beta1 hβ0 hβ1 t
  have hpow : c.beta1 ^ (t + 1 + 1) ≤ c.beta1 ^ (t + 1) :=
    pow_le_pow_of_le_one hβ0 hβ1.le (by omega)
  exact div_le_div_of_nonneg_left (sub_nonneg.mpr hβ1.le) hB (by linarith)

/-! ## Exponentially weighted sums -/

/-- `∑_{k < N} (1 - β) β^(N-1-k) a_k`, the value at time `N` of the recurrence
`x_{k+1} = β x_k + (1 - β) a_k` started at zero. -/
def expWeightedSum (β : ℝ) (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (1 - β) * β ^ (N - 1 - k) * a k

theorem expWeightedSum_zero (β : ℝ) (a : ℕ → ℝ) : expWeightedSum β a 0 = 0 := by
  simp [expWeightedSum]

theorem expWeightedSum_succ (β : ℝ) (a : ℕ → ℝ) (N : ℕ) :
    expWeightedSum β a (N + 1) = β * expWeightedSum β a N + (1 - β) * a N := by
  unfold expWeightedSum
  rw [Finset.sum_range_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k < N := Finset.mem_range.mp hk
    rw [show N + 1 - 1 - k = N - 1 - k + 1 by omega, pow_succ]
    ring
  · rw [show N + 1 - 1 - N = 0 by omega, pow_zero, mul_one]

theorem expWeightedSum_add (β : ℝ) (a b : ℕ → ℝ) (N : ℕ) :
    expWeightedSum β (fun k => a k + b k) N = expWeightedSum β a N + expWeightedSum β b N := by
  unfold expWeightedSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  ring

theorem expWeightedSum_nonneg (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, k < N → 0 ≤ a k) :
    0 ≤ expWeightedSum β a N := by
  unfold expWeightedSum
  apply Finset.sum_nonneg
  intro k hk
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ1) (pow_nonneg hβ0 _))
    (h k (Finset.mem_range.mp hk))

/-- Pointwise order of the inputs gives order of the weighted sums, for `0 ≤ β ≤ 1`. -/
theorem expWeightedSum_le (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) (a b : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, k < N → a k ≤ b k) :
    expWeightedSum β a N ≤ expWeightedSum β b N := by
  unfold expWeightedSum
  apply Finset.sum_le_sum
  intro k hk
  exact mul_le_mul_of_nonneg_left (h k (Finset.mem_range.mp hk))
    (mul_nonneg (sub_nonneg.mpr hβ1) (pow_nonneg hβ0 _))

/-- Strict order when the last input is strictly ordered and `β < 1`. -/
theorem expWeightedSum_lt_succ (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (a b : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, k < N → a k ≤ b k) (hN : a N < b N) :
    expWeightedSum β a (N + 1) < expWeightedSum β b (N + 1) := by
  rw [expWeightedSum_succ, expWeightedSum_succ]
  have h1 := mul_le_mul_of_nonneg_left (expWeightedSum_le β hβ0 hβ1.le a b N h) hβ0
  have h2 := mul_lt_mul_of_pos_left hN (sub_pos.mpr hβ1)
  linarith

/-- A linear recurrence with constant coefficient `β`, solved. -/
theorem linear_recurrence_eq (β : ℝ) (x a : ℕ → ℝ) (N : ℕ)
    (h : ∀ k, k < N → x (k + 1) = β * x k + (1 - β) * a k) :
    x N = β ^ N * x 0 + expWeightedSum β a N := by
  induction N with
  | zero => simp [expWeightedSum]
  | succ N ih =>
    rw [h N (by omega), ih (fun k hk => h k (by omega)), expWeightedSum_succ, pow_succ]
    ring

/-! ## Runs of the coupled recurrence -/

/-- The supplied vector of the update from run state `k` to run state `k + 1`. -/
def runSupplied (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (k : ℕ) (i : Fin n) : ℝ :=
  input k (paperRun p η false input initial k) i

/-- The L2 term `λ_k θ_k` of the same update. -/
def runL2Term (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (k : ℕ) (i : Fin n) : ℝ :=
  (p k).regularization * (paperRun p η false input initial k).param i

/-- The summed vector of the same update, Algorithm 2's `g + λ θ`. -/
def runSummed (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (k : ℕ) (i : Fin n) : ℝ :=
  runSupplied p η input initial k i + runL2Term p η input initial k i

theorem paperRun_succ (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (k : ℕ) :
    paperRun p η false input initial (k + 1) =
      adamL2Step (p k) (η k) (paperRun p η false input initial k)
        (input k (paperRun p η false input initial k)) :=
  rfl

theorem paperRun_step (p : ℕ → AdamConfig) (η : ℕ → ℝ) (decoupled : Bool)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) :
    (paperRun p η decoupled input initial k).step = initial.step + k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (paperRun p η decoupled input initial k).step + 1 = initial.step + (k + 1)
    rw [ih]
    omega

theorem run_firstMoment_succ (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) (i : Fin n) :
    (paperRun p η false input initial (k + 1)).firstMoment i =
      (p k).beta1 * (paperRun p η false input initial k).firstMoment i +
        (1 - (p k).beta1) * runSummed p η input initial k i :=
  rfl

theorem run_secondMoment_succ (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) (i : Fin n) :
    (paperRun p η false input initial (k + 1)).secondMoment i =
      (p k).beta2 * (paperRun p η false input initial k).secondMoment i +
        (1 - (p k).beta2) * runSummed p η input initial k i ^ 2 :=
  rfl

/-- With `β₂ = β` at every update before `N`, the second moment of the run is the decayed
initial value plus the weighted sum of the squared summed inputs `g_k + λ_k θ_k`. -/
theorem run_secondMoment_eq (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : ∀ k, k < N → (p k).beta2 = β) (i : Fin n) :
    (paperRun p η false input initial N).secondMoment i =
      β ^ N * initial.secondMoment i +
        expWeightedSum β (fun k => runSummed p η input initial k i ^ 2) N :=
  linear_recurrence_eq β (fun k => (paperRun p η false input initial k).secondMoment i)
    (fun k => runSummed p η input initial k i ^ 2) N (fun k hk => by
      show (paperRun p η false input initial (k + 1)).secondMoment i =
        β * (paperRun p η false input initial k).secondMoment i +
          (1 - β) * runSummed p η input initial k i ^ 2
      rw [run_secondMoment_succ, hβ k hk])

/-- Second moments of two coordinates of possibly different runs with the same constant
`β ∈ [0, 1]`: ordered initial values and pointwise ordered magnitudes of the summed inputs
give ordered second moments. The order concerns the summed inputs, not the parameters or the
supplied vectors separately. -/
theorem run_secondMoment_le (p q : ℕ → AdamConfig) (η ζ : ℕ → ℝ)
    (input input' : ℕ → AdamState n → Vec n) (initial initial' : AdamState n) (β : ℝ)
    (N : ℕ) (i j : Fin n) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hp : ∀ k, k < N → (p k).beta2 = β) (hq : ∀ k, k < N → (q k).beta2 = β)
    (h0 : initial.secondMoment i ≤ initial'.secondMoment j)
    (hu : ∀ k, k < N →
      |runSummed p η input initial k i| ≤ |runSummed q ζ input' initial' k j|) :
    (paperRun p η false input initial N).secondMoment i ≤
      (paperRun q ζ false input' initial' N).secondMoment j := by
  rw [run_secondMoment_eq p η input initial β N hp i,
    run_secondMoment_eq q ζ input' initial' β N hq j]
  have h1 := mul_le_mul_of_nonneg_left h0 (pow_nonneg hβ0 N)
  have h2 := expWeightedSum_le β hβ0 hβ1 (fun k => runSummed p η input initial k i ^ 2)
    (fun k => runSummed q ζ input' initial' k j ^ 2) N (fun k hk => sq_le_sq.mpr (hu k hk))
  linarith

/-- The strict form: `β < 1` and a strictly larger summed magnitude at the last update. -/
theorem run_secondMoment_lt (p q : ℕ → AdamConfig) (η ζ : ℕ → ℝ)
    (input input' : ℕ → AdamState n → Vec n) (initial initial' : AdamState n) (β : ℝ)
    (N : ℕ) (i j : Fin n) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hp : ∀ k, k ≤ N → (p k).beta2 = β) (hq : ∀ k, k ≤ N → (q k).beta2 = β)
    (h0 : initial.secondMoment i ≤ initial'.secondMoment j)
    (hu : ∀ k, k < N →
      |runSummed p η input initial k i| ≤ |runSummed q ζ input' initial' k j|)
    (hlast : |runSummed p η input initial N i| < |runSummed q ζ input' initial' N j|) :
    (paperRun p η false input initial (N + 1)).secondMoment i <
      (paperRun q ζ false input' initial' (N + 1)).secondMoment j := by
  rw [run_secondMoment_eq p η input initial β (N + 1) (fun k hk => hp k (by omega)) i,
    run_secondMoment_eq q ζ input' initial' β (N + 1) (fun k hk => hq k (by omega)) j]
  have h1 := mul_le_mul_of_nonneg_left h0 (pow_nonneg hβ0 (N + 1))
  have h2 := expWeightedSum_lt_succ β hβ0 hβ1 (fun k => runSummed p η input initial k i ^ 2)
    (fun k => runSummed q ζ input' initial' k j ^ 2) N (fun k hk => sq_le_sq.mpr (hu k hk))
    (sq_lt_sq.mpr hlast)
  linarith

/-- With `β₁ = β` at every update before `N`, the first moment of the run is the decayed
initial value, plus the weighted supplied vectors, plus the weighted L2 terms. -/
theorem run_firstMoment_eq (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : ∀ k, k < N → (p k).beta1 = β) (i : Fin n) :
    (paperRun p η false input initial N).firstMoment i =
      β ^ N * initial.firstMoment i +
        expWeightedSum β (fun k => runSupplied p η input initial k i) N +
        expWeightedSum β (fun k => runL2Term p η input initial k i) N := by
  have h : (paperRun p η false input initial N).firstMoment i =
      β ^ N * initial.firstMoment i +
        expWeightedSum β (fun k => runSupplied p η input initial k i +
          runL2Term p η input initial k i) N :=
    linear_recurrence_eq β (fun k => (paperRun p η false input initial k).firstMoment i)
      (fun k => runSummed p η input initial k i) N (fun k hk => by
        show (paperRun p η false input initial (k + 1)).firstMoment i =
          β * (paperRun p η false input initial k).firstMoment i +
            (1 - β) * runSummed p η input initial k i
        rw [run_firstMoment_succ, hβ k hk])
  rw [h, expWeightedSum_add]
  ring

/-- The accumulated L2 part of the first moment satisfies the first-moment recurrence driven
by the current L2 term alone. -/
theorem run_l2Moment_succ (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ) (i : Fin n) :
    expWeightedSum β (fun k => runL2Term p η input initial k i) (N + 1) =
      β * expWeightedSum β (fun k => runL2Term p η input initial k i) N +
        (1 - β) * runL2Term p η input initial N i :=
  expWeightedSum_succ β _ N

/-- The corrected second moment of the update from run state `k`. -/
def runCorrectedSecondMoment (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) (i : Fin n) : ℝ :=
  correctedSecondMoment (p k) (η k) (paperRun p η false input initial k)
    (input k (paperRun p η false input initial k)) i

/-- The current L2 coefficient of the update from run state `k`. -/
def runCurrentL2Coeff (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (k : ℕ) (i : Fin n) : ℝ :=
  currentL2Coeff (p k) (η k) (paperRun p η false input initial k).step
    (runCorrectedSecondMoment p η input initial k i)

theorem runCorrectedSecondMoment_eq (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) (i : Fin n) :
    runCorrectedSecondMoment p η input initial k i =
      (paperRun p η false input initial (k + 1)).secondMoment i /
        (1 - (p k).beta2 ^ (initial.step + k + 1)) := by
  unfold runCorrectedSecondMoment correctedSecondMoment biasCorrect
  rw [paperRun_step, ← paperRun_succ p η input initial k]

/-- The run form of the exact step decomposition. -/
theorem run_param_decomposition (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (k : ℕ) (i : Fin n) :
    (paperRun p η false input initial (k + 1)).param i =
      (paperRun p η false input initial k).param i -
        momentShare (p k) (η k) (paperRun p η false input initial k).step
          (runCorrectedSecondMoment p η input initial k i)
          ((p k).beta1 * (paperRun p η false input initial k).firstMoment i +
            (1 - (p k).beta1) * runSupplied p η input initial k i) -
        runCurrentL2Coeff p η input initial k i *
          (paperRun p η false input initial k).param i := by
  rw [paperRun_succ p η input initial k]
  exact adamL2Step_param_decomposition (p k) (η k) _ _ i

/-- Within one run with constant `β₂ = β ∈ [0, 1)`: if coordinate `j` has an initial second
moment and summed magnitudes `|g_k + λ_k θ_k|` at least those of coordinate `i` at every
update up to `N`, then the current L2 coefficient of `j` at update `N` is at most that of
`i`. -/
theorem run_currentL2Coeff_anti (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ) (i j : Fin n)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : ∀ k, k ≤ N → (p k).beta2 = β)
    (hN : 0 ≤ currentL2Numerator (p N) (η N) (paperRun p η false input initial N).step)
    (hε : 0 < (p N).epsilon) (h0 : initial.secondMoment i ≤ initial.secondMoment j)
    (hu : ∀ k, k ≤ N →
      |runSummed p η input initial k i| ≤ |runSummed p η input initial k j|) :
    runCurrentL2Coeff p η input initial N j ≤ runCurrentL2Coeff p η input initial N i := by
  have hB := bias_denominator_pos β hβ0 hβ1 (initial.step + N)
  have hv := run_secondMoment_le p p η η input input initial initial β (N + 1) i j hβ0 hβ1.le
    (fun k hk => hp k (by omega)) (fun k hk => hp k (by omega)) h0
    (fun k hk => hu k (by omega))
  have hw : runCorrectedSecondMoment p η input initial N i ≤
      runCorrectedSecondMoment p η input initial N j := by
    rw [runCorrectedSecondMoment_eq, runCorrectedSecondMoment_eq, hp N le_rfl]
    exact div_le_div_of_nonneg_right hv hB.le
  exact currentL2Coeff_anti (p N) (η N) _ hN hε hw

/-- The strict form: positive numerator, nonnegative initial second moment of `i`, and a
strictly larger summed magnitude of `j` at update `N`. -/
theorem run_currentL2Coeff_strictAnti (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ) (i j : Fin n)
    (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hp : ∀ k, k ≤ N → (p k).beta2 = β)
    (hN : 0 < currentL2Numerator (p N) (η N) (paperRun p η false input initial N).step)
    (hε : 0 < (p N).epsilon) (hv0 : 0 ≤ initial.secondMoment i)
    (h0 : initial.secondMoment i ≤ initial.secondMoment j)
    (hu : ∀ k, k < N →
      |runSummed p η input initial k i| ≤ |runSummed p η input initial k j|)
    (hlast : |runSummed p η input initial N i| < |runSummed p η input initial N j|) :
    runCurrentL2Coeff p η input initial N j < runCurrentL2Coeff p η input initial N i := by
  have hB := bias_denominator_pos β hβ0 hβ1 (initial.step + N)
  have hv := run_secondMoment_lt p p η η input input initial initial β N i j hβ0 hβ1 hp hp h0
    hu hlast
  have hnn : 0 ≤ (paperRun p η false input initial (N + 1)).secondMoment i := by
    rw [run_secondMoment_eq p η input initial β (N + 1) (fun k hk => hp k (by omega)) i]
    exact add_nonneg (mul_nonneg (pow_nonneg hβ0 _) hv0)
      (expWeightedSum_nonneg β hβ0 hβ1.le _ _ (fun k _ => sq_nonneg _))
  have hw0 : 0 ≤ runCorrectedSecondMoment p η input initial N i := by
    rw [runCorrectedSecondMoment_eq, hp N le_rfl]
    exact div_nonneg hnn hB.le
  have hw : runCorrectedSecondMoment p η input initial N i <
      runCorrectedSecondMoment p η input initial N j := by
    rw [runCorrectedSecondMoment_eq, runCorrectedSecondMoment_eq, hp N le_rfl]
    exact div_lt_div_of_pos_right hv hB
  exact currentL2Coeff_strictAnti (p N) (η N) _ hN hε hw0 hw

/-- Share of the decayed initial first moment in the decrease at update `N`, for a run with
`β₁ = β` up to `N`. -/
def runInitialShare (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (β : ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  momentShare (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i) (β ^ (N + 1) * initial.firstMoment i)

/-- Share of the accumulated supplied vectors, including the current one, in the decrease at
update `N`. -/
def runSuppliedShare (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (β : ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  momentShare (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i)
    (expWeightedSum β (fun k => runSupplied p η input initial k i) (N + 1))

/-- Share of the accumulated past L2 terms `λ_k θ_k`, `k < N`, in the decrease at update
`N`. -/
def runPastL2Share (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (β : ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  momentShare (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i)
    (β * expWeightedSum β (fun k => runL2Term p η input initial k i) N)

/-- Share of all accumulated L2 terms `λ_k θ_k`, `k ≤ N`, including the current one, in the
decrease at update `N`. -/
def runTotalL2Share (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n)
    (initial : AdamState n) (β : ℝ) (N : ℕ) (i : Fin n) : ℝ :=
  momentShare (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i)
    (expWeightedSum β (fun k => runL2Term p η input initial k i) (N + 1))

/-- Exact split of the decrease at update `N` of a run with `β₁ = β` up to `N`: the shares
of the decayed initial first moment, of the accumulated supplied vectors, of the accumulated
past L2 terms, and the current L2 share. All shares use the actual denominator of the
update. -/
theorem run_decrease_split (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : ∀ k, k ≤ N → (p k).beta1 = β) (i : Fin n) :
    (paperRun p η false input initial N).param i -
        (paperRun p η false input initial (N + 1)).param i =
      runInitialShare p η input initial β N i + runSuppliedShare p η input initial β N i +
        runPastL2Share p η input initial β N i +
        runCurrentL2Coeff p η input initial N i *
          (paperRun p η false input initial N).param i := by
  have hβN : (p N).beta1 = β := hβ N le_rfl
  have hdec : (paperRun p η false input initial N).param i -
      (paperRun p η false input initial (N + 1)).param i =
      momentShare (p N) (η N) (paperRun p η false input initial N).step
        (runCorrectedSecondMoment p η input initial N i)
        ((paperRun p η false input initial (N + 1)).firstMoment i) :=
    adamL2Step_decrease (p N) (η N) (paperRun p η false input initial N)
      (input N (paperRun p η false input initial N)) i
  have hm := run_firstMoment_eq p η input initial β (N + 1) (fun k hk => hβ k (by omega)) i
  have hl : expWeightedSum β (fun k => runL2Term p η input initial k i) (N + 1) =
      β * expWeightedSum β (fun k => runL2Term p η input initial k i) N +
        (1 - β) * ((p N).regularization * (paperRun p η false input initial N).param i) :=
    run_l2Moment_succ p η input initial β N i
  rw [hdec, hm, hl]
  have hcur := momentShare_current (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i)
    ((paperRun p η false input initial N).param i)
  rw [hβN] at hcur
  rw [momentShare_add, momentShare_add, momentShare_add, hcur]
  unfold runInitialShare runSuppliedShare runPastL2Share runCurrentL2Coeff
  ring

/-- The share of all accumulated L2 terms is the share of the past L2 terms plus the current
L2 share. -/
theorem runTotalL2Share_eq (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : (p N).beta1 = β) (i : Fin n) :
    runTotalL2Share p η input initial β N i =
      runPastL2Share p η input initial β N i +
        runCurrentL2Coeff p η input initial N i *
          (paperRun p η false input initial N).param i := by
  have hl : expWeightedSum β (fun k => runL2Term p η input initial k i) (N + 1) =
      β * expWeightedSum β (fun k => runL2Term p η input initial k i) N +
        (1 - β) * ((p N).regularization * (paperRun p η false input initial N).param i) :=
    run_l2Moment_succ p η input initial β N i
  have hcur := momentShare_current (p N) (η N) (paperRun p η false input initial N).step
    (runCorrectedSecondMoment p η input initial N i)
    ((paperRun p η false input initial N).param i)
  rw [hβ] at hcur
  unfold runTotalL2Share runPastL2Share runCurrentL2Coeff
  rw [hl, momentShare_add, hcur]

/-- The decrease at update `N` as the shares of the initial first moment, of the supplied
vectors and of all L2 terms. -/
theorem run_decrease_split_total (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : ∀ k, k ≤ N → (p k).beta1 = β) (i : Fin n) :
    (paperRun p η false input initial N).param i -
        (paperRun p η false input initial (N + 1)).param i =
      runInitialShare p η input initial β N i + runSuppliedShare p η input initial β N i +
        runTotalL2Share p η input initial β N i := by
  rw [run_decrease_split p η input initial β N hβ i,
    runTotalL2Share_eq p η input initial β N (hβ N le_rfl) i]
  ring

/-- If the current parameter is zero, the current L2 share vanishes, while the shares of the
initial first moment, the supplied vectors and the past L2 terms remain. -/
theorem run_decrease_of_param_zero (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (β : ℝ) (N : ℕ)
    (hβ : ∀ k, k ≤ N → (p k).beta1 = β) (i : Fin n)
    (hθ : (paperRun p η false input initial N).param i = 0) :
    (paperRun p η false input initial N).param i -
        (paperRun p η false input initial (N + 1)).param i =
      runInitialShare p η input initial β N i + runSuppliedShare p η input initial β N i +
        runPastL2Share p η input initial β N i := by
  rw [run_decrease_split p η input initial β N hβ i]
  rw [show runCurrentL2Coeff p η input initial N i *
      (paperRun p η false input initial N).param i = 0 by rw [hθ, mul_zero], add_zero]

/-! ## Difference from the step without regularization -/

/-- In the decoupled branch the moments do not depend on `λ`, so at every state and for every
supplied vector the step without decay exceeds the step with decay by exactly `η λ θ_i`. -/
theorem adamW_regularization_effect (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n)
    (i : Fin n) :
    (adamWStep {c with regularization := 0} η s g).param i - (adamWStep c η s g).param i =
      η * c.regularization * s.param i := by
  show s.param i - η * (adamDirection {c with regularization := 0} (s.step + 1)
        (firstMomentUpdate c.beta1 s.firstMoment g)
        (secondMomentUpdate c.beta2 s.secondMoment g) i + 0 * s.param i) -
      (s.param i - η * (adamDirection c (s.step + 1)
        (firstMomentUpdate c.beta1 s.firstMoment g)
        (secondMomentUpdate c.beta2 s.secondMoment g) i + c.regularization * s.param i)) =
      η * c.regularization * s.param i
  have hd : adamDirection {c with regularization := 0} (s.step + 1)
      (firstMomentUpdate c.beta1 s.firstMoment g)
      (secondMomentUpdate c.beta2 s.secondMoment g) i =
      adamDirection c (s.step + 1) (firstMomentUpdate c.beta1 s.firstMoment g)
        (secondMomentUpdate c.beta2 s.secondMoment g) i :=
    rfl
  rw [hd]
  ring

/-- The first coupled step from the initial state with supplied vector `g`: both bias
corrections cancel, and the step is `η α u_i / (|u_i| + ε)` with `u_i = g_i + λ θ_i`. -/
theorem adamL2_first_step_param (c : AdamConfig) (η : ℝ) (θ g : Vec n) (hβ1 : c.beta1 < 1)
    (hβ2 : c.beta2 < 1) (i : Fin n) :
    (adamL2Step c η (initialAdamState θ) g).param i =
      θ i - η * (c.learningRate * (g i + c.regularization * θ i) /
        (|g i + c.regularization * θ i| + c.epsilon)) := by
  have hb1 : 1 - c.beta1 ≠ 0 := ne_of_gt (sub_pos.mpr hβ1)
  have hb2 : 1 - c.beta2 ≠ 0 := ne_of_gt (sub_pos.mpr hβ2)
  have hm : (c.beta1 * 0 + (1 - c.beta1) * (g i + c.regularization * θ i)) /
      (1 - c.beta1 ^ (0 + 1)) = g i + c.regularization * θ i := by
    rw [mul_zero, zero_add, zero_add, pow_one, mul_div_cancel_left₀ _ hb1]
  have hv : Real.sqrt ((c.beta2 * 0 + (1 - c.beta2) * (g i + c.regularization * θ i) ^ 2) /
      (1 - c.beta2 ^ (0 + 1))) = |g i + c.regularization * θ i| := by
    rw [mul_zero, zero_add, zero_add, pow_one, mul_div_cancel_left₀ _ hb2,
      Real.sqrt_sq_eq_abs]
  rw [adamL2Step_param]
  show θ i - η * (c.learningRate *
      ((c.beta1 * 0 + (1 - c.beta1) * (g i + c.regularization * θ i)) /
        (1 - c.beta1 ^ (0 + 1))) /
      (Real.sqrt ((c.beta2 * 0 + (1 - c.beta2) * (g i + c.regularization * θ i) ^ 2) /
        (1 - c.beta2 ^ (0 + 1))) + c.epsilon)) = _
  rw [hm, hv]

/-- When `g_i` and `λ θ_i` do not have opposite signs, the first step without regularization
exceeds the first coupled step by `η α ε λ θ_i / ((|g_i| + ε)(|g_i| + |λ θ_i| + ε))`. -/
theorem adamL2_first_step_regularization_effect (c : AdamConfig) (η : ℝ) (θ g : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (hε : 0 < c.epsilon) (i : Fin n)
    (hsign : 0 ≤ g i * (c.regularization * θ i)) :
    (adamL2Step {c with regularization := 0} η (initialAdamState θ) g).param i -
        (adamL2Step c η (initialAdamState θ) g).param i =
      η * c.learningRate * c.epsilon * (c.regularization * θ i) /
        ((|g i| + c.epsilon) * (|g i| + |c.regularization * θ i| + c.epsilon)) := by
  rw [adamL2_first_step_param {c with regularization := 0} η θ g hβ1 hβ2 i,
    adamL2_first_step_param c η θ g hβ1 hβ2 i]
  show θ i - η * (c.learningRate * (g i + 0 * θ i) / (|g i + 0 * θ i| + c.epsilon)) -
      (θ i - η * (c.learningRate * (g i + c.regularization * θ i) /
        (|g i + c.regularization * θ i| + c.epsilon))) = _
  rw [zero_mul, add_zero]
  rcases mul_nonneg_iff.mp hsign with ⟨hg, hl⟩ | ⟨hg, hl⟩
  · rw [abs_of_nonneg hg, abs_of_nonneg hl, abs_of_nonneg (add_nonneg hg hl)]
    have hA : g i + c.epsilon ≠ 0 := ne_of_gt (by linarith)
    have hB : g i + c.regularization * θ i + c.epsilon ≠ 0 := ne_of_gt (by linarith)
    have e : θ i - η * (c.learningRate * g i / (g i + c.epsilon)) -
        (θ i - η * (c.learningRate * (g i + c.regularization * θ i) /
          (g i + c.regularization * θ i + c.epsilon))) =
        η * c.learningRate * ((g i + c.regularization * θ i) /
          (g i + c.regularization * θ i + c.epsilon) - g i / (g i + c.epsilon)) := by
      ring
    rw [e, div_sub_div _ _ hB hA,
      show (g i + c.regularization * θ i) * (g i + c.epsilon) -
          (g i + c.regularization * θ i + c.epsilon) * g i =
        c.epsilon * (c.regularization * θ i) by ring]
    ring
  · rw [abs_of_nonpos hg, abs_of_nonpos hl, abs_of_nonpos (add_nonpos hg hl)]
    have hA : -g i + c.epsilon ≠ 0 := ne_of_gt (by linarith)
    have hB : -(g i + c.regularization * θ i) + c.epsilon ≠ 0 := ne_of_gt (by linarith)
    have e : θ i - η * (c.learningRate * g i / (-g i + c.epsilon)) -
        (θ i - η * (c.learningRate * (g i + c.regularization * θ i) /
          (-(g i + c.regularization * θ i) + c.epsilon))) =
        η * c.learningRate * ((g i + c.regularization * θ i) /
          (-(g i + c.regularization * θ i) + c.epsilon) - g i / (-g i + c.epsilon)) := by
      ring
    rw [e, div_sub_div _ _ hB hA,
      show (g i + c.regularization * θ i) * (-g i + c.epsilon) -
          (-(g i + c.regularization * θ i) + c.epsilon) * g i =
        c.epsilon * (c.regularization * θ i) by ring]
    ring

/-- Comparison with the decoupled difference `η λ θ_i`: for positive `η`, `λ`, `θ_i` and a
nonnegative `g_i`, regularization moves the first coupled step by less than it moves the
first decoupled step exactly when `α ε < (g_i + ε)(g_i + λ θ_i + ε)`. -/
theorem first_step_effect_lt_decoupled_iff (c : AdamConfig) (η : ℝ) (θ g : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (hε : 0 < c.epsilon) (hη : 0 < η)
    (hlam : 0 < c.regularization) (i : Fin n) (hθ : 0 < θ i) (hg : 0 ≤ g i) :
    (adamL2Step {c with regularization := 0} η (initialAdamState θ) g).param i -
        (adamL2Step c η (initialAdamState θ) g).param i <
      (adamWStep {c with regularization := 0} η (initialAdamState θ) g).param i -
        (adamWStep c η (initialAdamState θ) g).param i ↔
      c.learningRate * c.epsilon <
        (g i + c.epsilon) * (g i + c.regularization * θ i + c.epsilon) := by
  have hl : 0 < c.regularization * θ i := mul_pos hlam hθ
  rw [adamL2_first_step_regularization_effect c η θ g hβ1 hβ2 hε i
      (mul_nonneg hg hl.le), adamW_regularization_effect c η (initialAdamState θ) g i,
    abs_of_nonneg hg, abs_of_pos hl]
  have hD : 0 < (g i + c.epsilon) * (g i + c.regularization * θ i + c.epsilon) :=
    mul_pos (by linarith) (by linarith)
  have hpos : 0 < η * (c.regularization * θ i) := mul_pos hη hl
  show η * c.learningRate * c.epsilon * (c.regularization * θ i) /
      ((g i + c.epsilon) * (g i + c.regularization * θ i + c.epsilon)) <
      η * c.regularization * (initialAdamState θ).param i ↔ _
  rw [show (initialAdamState θ).param i = θ i from rfl, div_lt_iff₀ hD,
    show η * c.learningRate * c.epsilon * (c.regularization * θ i) =
      η * (c.regularization * θ i) * (c.learningRate * c.epsilon) by ring,
    show η * c.regularization * θ i *
        ((g i + c.epsilon) * (g i + c.regularization * θ i + c.epsilon)) =
      η * (c.regularization * θ i) *
        ((g i + c.epsilon) * (g i + c.regularization * θ i + c.epsilon)) by ring,
    mul_lt_mul_iff_right₀ hpos]

end AdamW.ShrinkageHistory
