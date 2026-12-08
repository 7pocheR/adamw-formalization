import AdamW.AdamInequivalence

/-!
# Relative shrinkage coefficients of the regularization term

Source statements in arXiv:1711.05101v3 (`iclr2019_crc.tex`). Line 164: with adaptive
gradients, L2 regularization leads to weights with large historic parameter and/or
gradient amplitudes being regularized less than with weight decay. Lines 379-380: weights
with large typical gradient magnitude `s` are regularized by a smaller relative amount
under L2, whereas decoupled weight decay uses the same rate `λ` for all weights.
Proposition 3 and its Appendix A proof: a fixed preconditioner `diag(s)⁻¹`, `s i > 0`.

Fixed diagonal scales. In the existing update `preconditionedL2 α μ (fun i => (s i)⁻¹)`,
the L2 term of coordinate `i` is `fixedL2Coeff α μ (s i) * θ i`, where
`fixedL2Coeff α μ s = α * μ / s`. The existing decoupled update `preconditionedWD α lam`
with the same preconditioner has the coordinate-independent coefficient `lam` in the same
place. With the zero supplied vector the coefficient is the relative decrease of the
parameter, and without overshoot it orders the resulting magnitudes; with a supplied
vector neither need hold.

First step of Algorithm 2. From `initialAdamState θ` with the zero supplied vector, the
existing `adamL2Step` multiplies coordinate `i` by `1 - firstStepL2Coeff c η (θ i)`, where
`firstStepL2Coeff c η x = η * α * λ / (|λ * x| + ε)`, and `adamWStep` multiplies it by
`1 - η * λ`. In this step the regularization vector `λθ` is the only input to both moments,
so the normalizing magnitude is `|λ θ i|`.

All statements are exact-real identities and inequalities about these definitions. Adam
states other than the initial state, nonzero supplied vectors in Adam, several steps,
floating-point execution, the released source and empirical effects are not treated here.
-/

noncomputable section

namespace AdamW.ShrinkageMonotonicity

variable {n : ℕ}

/-! ## Fixed positive diagonal scales -/

/-- Coefficient of `θ i` in the L2 term of the fixed-diagonal update whose preconditioner
entry is `s⁻¹`. -/
def fixedL2Coeff (α μ s : ℝ) : ℝ := α * μ / s

/-- The existing fixed-diagonal L2 update, coordinatewise: the preconditioned supplied
vector and the L2 term with coefficient `fixedL2Coeff`. No sign or nonvanishing
condition is needed for this identity. -/
theorem preconditionedL2_inv_apply (α μ : ℝ) (s θ g : Vec n) (i : Fin n) :
    preconditionedL2 α μ (fun j => (s j)⁻¹) θ g i =
      θ i - α * (s i)⁻¹ * g i - fixedL2Coeff α μ (s i) * θ i := by
  simp only [preconditionedL2, fixedL2Coeff]
  ring

/-- Decoupled decay under the same preconditioner: coefficient `lam` at every coordinate. -/
theorem preconditionedWD_inv_apply (α lam : ℝ) (s θ g : Vec n) (i : Fin n) :
    preconditionedWD α lam (fun j => (s j)⁻¹) θ g i =
      θ i - α * (s i)⁻¹ * g i - lam * θ i := by
  simp only [preconditionedWD]
  ring

/-- For every supplied vector, the two updates differ exactly by the difference of the
two coefficients times `θ i`. -/
theorem preconditioned_inv_sub (α μ lam : ℝ) (s θ g : Vec n) (i : Fin n) :
    preconditionedL2 α μ (fun j => (s j)⁻¹) θ g i -
        preconditionedWD α lam (fun j => (s j)⁻¹) θ g i =
      (lam - fixedL2Coeff α μ (s i)) * θ i := by
  rw [preconditionedL2_inv_apply α μ s θ g i, preconditionedWD_inv_apply α lam s θ g i]
  ring

/-- Nonincreasing in a positive scale when the numerator `α * μ` is nonnegative. -/
theorem fixedL2Coeff_anti (α μ : ℝ) (hαμ : 0 ≤ α * μ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (h : s₁ ≤ s₂) :
    fixedL2Coeff α μ s₂ ≤ fixedL2Coeff α μ s₁ := by
  unfold fixedL2Coeff
  exact div_le_div_of_nonneg_left hαμ hs₁ h

/-- Strictly decreasing between strictly ordered positive scales when `α * μ > 0`. -/
theorem fixedL2Coeff_strictAnti (α μ : ℝ) (hαμ : 0 < α * μ) {s₁ s₂ : ℝ} (hs₁ : 0 < s₁)
    (h : s₁ < s₂) :
    fixedL2Coeff α μ s₂ < fixedL2Coeff α μ s₁ := by
  unfold fixedL2Coeff
  exact div_lt_div_of_pos_left hαμ hs₁ h

/-- For a positive scale, the L2 coefficient is below a decoupled coefficient `lam`
exactly when `α * μ < lam * s`. No sign condition on `α`, `μ` or `lam` is used. -/
theorem fixedL2Coeff_lt_iff (α μ lam : ℝ) {s : ℝ} (hs : 0 < s) :
    fixedL2Coeff α μ s < lam ↔ α * μ < lam * s := by
  unfold fixedL2Coeff
  exact div_lt_iff₀ hs

/-- For a positive scale, the L2 coefficient exceeds `lam` exactly when `lam * s < α * μ`. -/
theorem lt_fixedL2Coeff_iff (α μ lam : ℝ) {s : ℝ} (hs : 0 < s) :
    lam < fixedL2Coeff α μ s ↔ lam * s < α * μ := by
  unfold fixedL2Coeff
  exact lt_div_iff₀ hs

/-- With the Proposition 1 matching `μ = lam / α`, a positive decay exceeds the L2
coefficient exactly at scales above one. -/
theorem matched_fixedL2Coeff_lt_iff (α lam : ℝ) (hα : α ≠ 0) (hlam : 0 < lam) {s : ℝ}
    (hs : 0 < s) :
    fixedL2Coeff α (lam / α) s < lam ↔ 1 < s := by
  rw [fixedL2Coeff_lt_iff α (lam / α) lam hs, mul_div_cancel₀ lam hα]
  exact lt_mul_iff_one_lt_right hlam

/-- With the same matching, the L2 coefficient exceeds a positive decay exactly at scales
below one. Decoupled decay is therefore not stronger at every scale. -/
theorem matched_lt_fixedL2Coeff_iff (α lam : ℝ) (hα : α ≠ 0) (hlam : 0 < lam) {s : ℝ}
    (hs : 0 < s) :
    lam < fixedL2Coeff α (lam / α) s ↔ s < 1 := by
  rw [lt_fixedL2Coeff_iff α (lam / α) lam hs, mul_div_cancel₀ lam hα]
  exact mul_lt_iff_lt_one_right hlam

/-- With the zero supplied vector, the L2 update multiplies coordinate `i` by
`1 - fixedL2Coeff α μ (s i)`. -/
theorem preconditionedL2_inv_zero (α μ : ℝ) (s θ : Vec n) (i : Fin n) :
    preconditionedL2 α μ (fun j => (s j)⁻¹) θ (fun _ => 0) i =
      (1 - fixedL2Coeff α μ (s i)) * θ i := by
  simp only [preconditionedL2, fixedL2Coeff]
  ring

/-- With the zero supplied vector and no overshoot (`fixedL2Coeff ≤ 1`), the magnitude
decreases by the fraction `fixedL2Coeff` of itself. -/
theorem abs_preconditionedL2_inv_zero (α μ : ℝ) (s θ : Vec n) (i : Fin n)
    (h1 : fixedL2Coeff α μ (s i) ≤ 1) :
    |preconditionedL2 α μ (fun j => (s j)⁻¹) θ (fun _ => 0) i| =
      |θ i| - fixedL2Coeff α μ (s i) * |θ i| := by
  rw [preconditionedL2_inv_zero α μ s θ i, abs_mul, abs_of_nonneg (sub_nonneg.mpr h1)]
  ring

/-- Zero supplied vector, equal magnitudes, `0 < s i ≤ s j`, nonnegative `α * μ` and no
overshoot at `i`: coordinate `j` keeps at least the magnitude of coordinate `i`. -/
theorem abs_preconditionedL2_inv_zero_le (α μ : ℝ) (hαμ : 0 ≤ α * μ) (s θ : Vec n)
    {i j : Fin n} (hi : 0 < s i) (hij : s i ≤ s j) (hθ : |θ i| = |θ j|)
    (h1 : fixedL2Coeff α μ (s i) ≤ 1) :
    |preconditionedL2 α μ (fun k => (s k)⁻¹) θ (fun _ => 0) i| ≤
      |preconditionedL2 α μ (fun k => (s k)⁻¹) θ (fun _ => 0) j| := by
  have hc : fixedL2Coeff α μ (s j) ≤ fixedL2Coeff α μ (s i) :=
    fixedL2Coeff_anti α μ hαμ hi hij
  rw [abs_preconditionedL2_inv_zero α μ s θ i h1,
    abs_preconditionedL2_inv_zero α μ s θ j (hc.trans h1), ← hθ]
  have hm := mul_le_mul_of_nonneg_right hc (abs_nonneg (θ i))
  linarith

/-! ## First step of Algorithm 2 from the initial state -/

/-- First-step coefficient of the L2 branch at a coordinate whose initial value is `x`. -/
def firstStepL2Coeff (c : AdamConfig) (η x : ℝ) : ℝ :=
  η * c.learningRate * c.regularization / (|c.regularization * x| + c.epsilon)

/-- Quantities produced by the first L2 step with the zero supplied vector. Both moments
contain only the regularization vector `λθ`; bias correction at the new step `1` removes
the factors `1 - β`; the square root of the corrected second moment is `|λ θ i|`. -/
theorem adamL2_first_step_zero_input_moments (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (i : Fin n) :
    (adamL2Step c η (initialAdamState θ) (fun _ => 0)).step = 1 ∧
      (adamL2Step c η (initialAdamState θ) (fun _ => 0)).firstMoment i =
        (1 - c.beta1) * (c.regularization * θ i) ∧
      (adamL2Step c η (initialAdamState θ) (fun _ => 0)).secondMoment i =
        (1 - c.beta2) * (c.regularization * θ i) ^ 2 ∧
      biasCorrect c.beta1 1 (adamL2Step c η (initialAdamState θ) (fun _ => 0)).firstMoment i =
        c.regularization * θ i ∧
      Real.sqrt (biasCorrect c.beta2 1
          (adamL2Step c η (initialAdamState θ) (fun _ => 0)).secondMoment i) =
        |c.regularization * θ i| := by
  have hb1 : 1 - c.beta1 ≠ 0 := ne_of_gt (sub_pos.mpr hβ1)
  have hb2 : 1 - c.beta2 ≠ 0 := ne_of_gt (sub_pos.mpr hβ2)
  have hm : (adamL2Step c η (initialAdamState θ) (fun _ => 0)).firstMoment i =
      (1 - c.beta1) * (c.regularization * θ i) := by
    simp [adamL2Step, adamStep, initialAdamState, firstMomentUpdate]
  have hv : (adamL2Step c η (initialAdamState θ) (fun _ => 0)).secondMoment i =
      (1 - c.beta2) * (c.regularization * θ i) ^ 2 := by
    simp [adamL2Step, adamStep, initialAdamState, secondMomentUpdate]
  refine ⟨rfl, hm, hv, ?_, ?_⟩
  · simp only [biasCorrect, pow_one]
    rw [hm, mul_div_cancel_left₀ _ hb1]
  · simp only [biasCorrect, pow_one]
    rw [hv, mul_div_cancel_left₀ _ hb2, Real.sqrt_sq_eq_abs]

/-- The first L2 step multiplies coordinate `i` by `1 - firstStepL2Coeff c η (θ i)`.
The parameter formula is the existing `AdamInequivalence.adamL2_first_step_zero_input_param`;
only the factorization is added here. -/
theorem adamL2_first_step_zero_input_coeff (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (i : Fin n) :
    (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i =
      (1 - firstStepL2Coeff c η (θ i)) * θ i := by
  rw [AdamInequivalence.adamL2_first_step_zero_input_param c η θ hβ1 hβ2]
  show θ i - η * (c.learningRate * (c.regularization * θ i) /
      (|c.regularization * θ i| + c.epsilon)) = (1 - firstStepL2Coeff c η (θ i)) * θ i
  unfold firstStepL2Coeff
  ring

/-- The decoupled first step multiplies every coordinate by `1 - η * λ`. -/
theorem adamW_first_step_zero_input_coeff (c : AdamConfig) (η : ℝ) (θ : Vec n) (i : Fin n) :
    (adamWStep c η (initialAdamState θ) (fun _ => 0)).param i =
      (1 - η * c.regularization) * θ i := by
  rw [AdamInequivalence.adamW_first_step_zero_input_param c η θ]
  show θ i - η * (c.regularization * θ i) = (1 - η * c.regularization) * θ i
  ring

/-- The two first-step parameters differ by the difference of the coefficients times
`θ i`, with the same configuration and schedule multiplier. -/
theorem adamL2_sub_adamW_first_step (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (i : Fin n) :
    (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i -
        (adamWStep c η (initialAdamState θ) (fun _ => 0)).param i =
      (η * c.regularization - firstStepL2Coeff c η (θ i)) * θ i := by
  rw [adamL2_first_step_zero_input_coeff c η θ hβ1 hβ2 i,
    adamW_first_step_zero_input_coeff c η θ i]
  ring

/-- For a nonzero coordinate, the relative decrease of the first L2 step is the
coefficient. -/
theorem adamL2_first_step_relative_decrease (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) (i : Fin n) (hθ : θ i ≠ 0) :
    (θ i - (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i) / θ i =
      firstStepL2Coeff c η (θ i) := by
  rw [adamL2_first_step_zero_input_coeff c η θ hβ1 hβ2 i]
  rw [show θ i - (1 - firstStepL2Coeff c η (θ i)) * θ i =
      firstStepL2Coeff c η (θ i) * θ i by ring]
  rw [mul_div_assoc, div_self hθ, mul_one]

/-- Nonincreasing in the magnitude of the initial coordinate, for a nonnegative numerator
`η * α * λ` and positive `ε`. -/
theorem firstStepL2Coeff_anti (c : AdamConfig) (η : ℝ)
    (hN : 0 ≤ η * c.learningRate * c.regularization) (hε : 0 < c.epsilon) {x y : ℝ}
    (hxy : |x| ≤ |y|) :
    firstStepL2Coeff c η y ≤ firstStepL2Coeff c η x := by
  have hpos : 0 < |c.regularization * x| + c.epsilon :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hle : |c.regularization * x| + c.epsilon ≤ |c.regularization * y| + c.epsilon := by
    rw [abs_mul, abs_mul]
    have h := mul_le_mul_of_nonneg_left hxy (abs_nonneg c.regularization)
    linarith
  unfold firstStepL2Coeff
  exact div_le_div_of_nonneg_left hN hpos hle

/-- Strictly decreasing in the magnitude of the initial coordinate, for a positive
numerator `η * α * λ` (which forces `λ ≠ 0`) and positive `ε`. -/
theorem firstStepL2Coeff_strictAnti (c : AdamConfig) (η : ℝ)
    (hN : 0 < η * c.learningRate * c.regularization) (hε : 0 < c.epsilon) {x y : ℝ}
    (hxy : |x| < |y|) :
    firstStepL2Coeff c η y < firstStepL2Coeff c η x := by
  have hlam : c.regularization ≠ 0 := by
    intro h
    rw [h, mul_zero] at hN
    exact lt_irrefl 0 hN
  have hpos : 0 < |c.regularization * x| + c.epsilon :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  have hlt : |c.regularization * x| + c.epsilon < |c.regularization * y| + c.epsilon := by
    rw [abs_mul, abs_mul]
    have h := mul_lt_mul_of_pos_left hxy (abs_pos.mpr hlam)
    linarith
  unfold firstStepL2Coeff
  exact div_lt_div_of_pos_left hN hpos hlt

/-- The coefficient depends on the initial coordinate only through its magnitude. -/
theorem firstStepL2Coeff_congr_abs (c : AdamConfig) (η : ℝ) {x y : ℝ} (h : |x| = |y|) :
    firstStepL2Coeff c η x = firstStepL2Coeff c η y := by
  unfold firstStepL2Coeff
  rw [abs_mul, abs_mul, h]

/-- Within one first step, a coordinate of larger magnitude is decreased by a relative
amount no larger than a coordinate of smaller magnitude. -/
theorem adamL2_first_step_relative_decrease_anti (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1)
    (hN : 0 ≤ η * c.learningRate * c.regularization) (hε : 0 < c.epsilon)
    {i j : Fin n} (hi : θ i ≠ 0) (hj : θ j ≠ 0) (hij : |θ i| ≤ |θ j|) :
    (θ j - (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param j) / θ j ≤
      (θ i - (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i) / θ i := by
  rw [adamL2_first_step_relative_decrease c η θ hβ1 hβ2 j hj,
    adamL2_first_step_relative_decrease c η θ hβ1 hβ2 i hi]
  exact firstStepL2Coeff_anti c η hN hε hij

/-- The strict form: positive numerator and strictly larger magnitude. -/
theorem adamL2_first_step_relative_decrease_strictAnti (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1)
    (hN : 0 < η * c.learningRate * c.regularization) (hε : 0 < c.epsilon)
    {i j : Fin n} (hi : θ i ≠ 0) (hj : θ j ≠ 0) (hij : |θ i| < |θ j|) :
    (θ j - (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param j) / θ j <
      (θ i - (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i) / θ i := by
  rw [adamL2_first_step_relative_decrease c η θ hβ1 hβ2 j hj,
    adamL2_first_step_relative_decrease c η θ hβ1 hβ2 i hi]
  exact firstStepL2Coeff_strictAnti c η hN hε hij

/-- The L2 coefficient is the decoupled coefficient `η * λ` of the same configuration and
schedule multiplier, multiplied by `α / (|λ x| + ε)`. -/
theorem firstStepL2Coeff_eq_decoupled_mul (c : AdamConfig) (η x : ℝ) :
    firstStepL2Coeff c η x =
      η * c.regularization * (c.learningRate / (|c.regularization * x| + c.epsilon)) := by
  unfold firstStepL2Coeff
  ring

private theorem firstStepL2Coeff_eq_mul_div (c : AdamConfig) (η x : ℝ) :
    firstStepL2Coeff c η x =
      η * (c.learningRate * c.regularization / (|c.regularization * x| + c.epsilon)) := by
  unfold firstStepL2Coeff
  ring

/-- Comparison with an arbitrary decoupled coefficient `η * lam`, for a positive schedule
multiplier and positive `ε`. No sign condition on `α`, `λ` or `lam` is used. -/
theorem firstStepL2Coeff_lt_iff (c : AdamConfig) (η x lam : ℝ) (hη : 0 < η)
    (hε : 0 < c.epsilon) :
    firstStepL2Coeff c η x < η * lam ↔
      c.learningRate * c.regularization < lam * (|c.regularization * x| + c.epsilon) := by
  have hD : 0 < |c.regularization * x| + c.epsilon :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [firstStepL2Coeff_eq_mul_div, mul_lt_mul_iff_right₀ hη, div_lt_iff₀ hD]

/-- The reverse strict comparison with `η * lam`. -/
theorem lt_firstStepL2Coeff_iff (c : AdamConfig) (η x lam : ℝ) (hη : 0 < η)
    (hε : 0 < c.epsilon) :
    η * lam < firstStepL2Coeff c η x ↔
      lam * (|c.regularization * x| + c.epsilon) < c.learningRate * c.regularization := by
  have hD : 0 < |c.regularization * x| + c.epsilon :=
    add_pos_of_nonneg_of_pos (abs_nonneg _) hε
  rw [firstStepL2Coeff_eq_mul_div, mul_lt_mul_iff_right₀ hη, lt_div_iff₀ hD]

/-- Algorithm 2's convention, the same `λ` in both branches: the L2 coefficient is below
the decoupled one exactly when `α < |λ x| + ε`. -/
theorem firstStepL2Coeff_lt_decoupled_iff (c : AdamConfig) (η x : ℝ) (hη : 0 < η)
    (hlam : 0 < c.regularization) (hε : 0 < c.epsilon) :
    firstStepL2Coeff c η x < η * c.regularization ↔
      c.learningRate < |c.regularization * x| + c.epsilon := by
  rw [firstStepL2Coeff_lt_iff c η x c.regularization hη hε, mul_comm c.learningRate,
    mul_lt_mul_iff_right₀ hlam]

/-- Same convention: the L2 coefficient exceeds the decoupled one exactly when
`|λ x| + ε < α`. Decoupled decay is therefore not numerically stronger at every
coordinate value. -/
theorem decoupled_lt_firstStepL2Coeff_iff (c : AdamConfig) (η x : ℝ) (hη : 0 < η)
    (hlam : 0 < c.regularization) (hε : 0 < c.epsilon) :
    η * c.regularization < firstStepL2Coeff c η x ↔
      |c.regularization * x| + c.epsilon < c.learningRate := by
  rw [lt_firstStepL2Coeff_iff c η x c.regularization hη hε, mul_comm c.learningRate,
    mul_lt_mul_iff_right₀ hlam]

/-- A convention in which the decoupled coefficient is multiplied by the base learning
rate, `η * (α * λ)`: the L2 coefficient is below it exactly when `1 < |λ x| + ε`. -/
theorem firstStepL2Coeff_lt_scaled_iff (c : AdamConfig) (η x : ℝ) (hη : 0 < η)
    (hαlam : 0 < c.learningRate * c.regularization) (hε : 0 < c.epsilon) :
    firstStepL2Coeff c η x < η * (c.learningRate * c.regularization) ↔
      1 < |c.regularization * x| + c.epsilon := by
  rw [firstStepL2Coeff_lt_iff c η x (c.learningRate * c.regularization) hη hε]
  exact lt_mul_iff_one_lt_right hαlam

/-- Under the same scaled convention, the L2 coefficient exceeds `η * (α * λ)` exactly
when `|λ x| + ε < 1`. -/
theorem scaled_lt_firstStepL2Coeff_iff (c : AdamConfig) (η x : ℝ) (hη : 0 < η)
    (hαlam : 0 < c.learningRate * c.regularization) (hε : 0 < c.epsilon) :
    η * (c.learningRate * c.regularization) < firstStepL2Coeff c η x ↔
      |c.regularization * x| + c.epsilon < 1 := by
  rw [lt_firstStepL2Coeff_iff c η x (c.learningRate * c.regularization) hη hε]
  exact mul_lt_iff_lt_one_right hαlam

end AdamW.ShrinkageMonotonicity
