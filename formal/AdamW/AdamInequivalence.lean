import AdamW.Optimizer
import AdamW.AdamSourcePaper

/-!
First-step inequivalence of the existing Adam and AdamW parameter maps, with
an arbitrary scalar candidate L2 coefficient. All arithmetic is over reals.
The witnesses use zero initial moments and a zero supplied update vector.
-/

noncomputable section

namespace AdamW.AdamInequivalence

open AdamSourcePaper

variable {n : ℕ}

/-- Bias correction cancels both first-step moment coefficients. -/
theorem adamL2_first_step_zero_input_param (c : AdamConfig) (η : ℝ) (θ : Vec n)
    (hβ1 : c.beta1 < 1) (hβ2 : c.beta2 < 1) :
    (adamL2Step c η (initialAdamState θ) (fun _ => 0)).param =
      fun i => θ i - η * (c.learningRate * (c.regularization * θ i) /
        (|c.regularization * θ i| + c.epsilon)) := by
  have hb1 : 1 - c.beta1 ≠ 0 := ne_of_gt (sub_pos.mpr hβ1)
  have hb2 : 1 - c.beta2 ≠ 0 := ne_of_gt (sub_pos.mpr hβ2)
  funext i
  simp [adamL2Step, adamStep, initialAdamState, firstMomentUpdate,
    secondMomentUpdate, adamDirection, biasCorrect, hb1, hb2,
    Real.sqrt_sq_eq_abs]

/-- With zero initial moments and supplied input, only decoupled decay acts. -/
theorem adamW_first_step_zero_input_param (c : AdamConfig) (η : ℝ) (θ : Vec n) :
    (adamWStep c η (initialAdamState θ) (fun _ => 0)).param =
      fun i => θ i - η * (c.regularization * θ i) := by
  funext i
  simp [adamWStep, adamStep, initialAdamState, firstMomentUpdate,
    secondMomentUpdate, adamDirection, biasCorrect]

private theorem scalar_first_step_separation (α ε η lam μ : ℝ)
    (hε : 0 < ε) (hdecay : η * lam ≠ 0) :
    1 - η * (α * μ / (|μ| + ε)) ≠ 1 - η * lam ∨
      2 - η * (α * (μ * 2) / (|μ * 2| + ε)) ≠ 2 - η * (lam * 2) := by
  classical
  have hη : η ≠ 0 := by
    intro hz
    exact hdecay (by simp [hz])
  have hlam : lam ≠ 0 := by
    intro hz
    exact hdecay (by simp [hz])
  by_cases h1 : 1 - η * (α * μ / (|μ| + ε)) = 1 - η * lam
  · right
    intro h2
    have he1 : α * μ / (|μ| + ε) = lam :=
      mul_left_cancel₀ hη (by linarith only [h1])
    have he2 : α * (μ * 2) / (|μ * 2| + ε) = lam * 2 :=
      mul_left_cancel₀ hη (by linarith only [h2])
    have hd1 : |μ| + ε ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg μ) hε)
    have hd2 : |μ * 2| + ε ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (abs_nonneg (μ * 2)) hε)
    have e1 := (div_eq_iff hd1).mp he1
    have e2 := (div_eq_iff hd2).mp he2
    have habs2 : |μ * 2| = 2 * |μ| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [habs2] at e2
    have hprod : lam * |μ| = 0 := by
      nlinarith only [e1, e2]
    have habs : |μ| = 0 := (mul_eq_zero.mp hprod).resolve_left hlam
    have hμ : μ = 0 := abs_eq_zero.mp habs
    have hzero : lam * ε = 0 := by
      simpa [hμ] using e1.symm
    exact (mul_ne_zero hlam (ne_of_gt hε)) hzero
  · exact Or.inl h1

/-- Every scalar candidate fails at constant initial parameter 1 or 2.
The positive learning-rate assumption specifies the ordinary optimizer regime;
the scalar obstruction itself also holds at other real learning rates. -/
theorem paper_first_step_separation (hn : 0 < n) (c : AdamConfig) (η μ : ℝ)
    (h : OrdinaryDomain c 0) (_hlr : 0 < c.learningRate)
    (hdecay : η * c.regularization ≠ 0) :
    (adamL2Step {c with regularization := μ} η
      (initialAdamState (fun _ : Fin n => 1)) (fun _ => 0)).param ≠
      (adamWStep c η (initialAdamState (fun _ : Fin n => 1)) (fun _ => 0)).param ∨
    (adamL2Step {c with regularization := μ} η
      (initialAdamState (fun _ : Fin n => 2)) (fun _ => 0)).param ≠
      (adamWStep c η (initialAdamState (fun _ : Fin n => 2)) (fun _ => 0)).param := by
  rcases scalar_first_step_separation c.learningRate c.epsilon η c.regularization μ
    h.epsilon_pos hdecay with h1 | h2
  · left
    intro heq
    have hi := congrFun heq (⟨0, hn⟩ : Fin n)
    rw [adamL2_first_step_zero_input_param {c with regularization := μ} η
      (fun _ : Fin n => 1) h.beta1_lt_one h.beta2_lt_one,
      adamW_first_step_zero_input_param c η (fun _ : Fin n => 1)] at hi
    exact h1 (by simpa only [mul_one] using hi)
  · right
    intro heq
    have hi := congrFun heq (⟨0, hn⟩ : Fin n)
    rw [adamL2_first_step_zero_input_param {c with regularization := μ} η
      (fun _ : Fin n => 2) h.beta1_lt_one h.beta2_lt_one,
      adamW_first_step_zero_input_param c η (fun _ : Fin n => 2)] at hi
    exact h2 hi

/-- A witness is supplied for each candidate, with all other coefficients fixed. -/
theorem paper_first_step_witness (hn : 0 < n) (c : AdamConfig) (η μ : ℝ)
    (h : OrdinaryDomain c 0) (hlr : 0 < c.learningRate)
    (hdecay : η * c.regularization ≠ 0) :
    ∃ θ : Vec n,
      (adamL2Step {c with regularization := μ} η (initialAdamState θ) (fun _ => 0)).param ≠
        (adamWStep c η (initialAdamState θ) (fun _ => 0)).param := by
  rcases paper_first_step_separation hn c η μ h hlr hdecay with h1 | h2
  · exact ⟨fun _ => 1, h1⟩
  · exact ⟨fun _ => 2, h2⟩

/-- No scalar coefficient makes the first-step parameter maps equal everywhere,
even when the supplied update vector is restricted to zero. -/
theorem paper_no_universal_first_step_equality (hn : 0 < n) (c : AdamConfig) (η : ℝ)
    (h : OrdinaryDomain c 0) (hlr : 0 < c.learningRate)
    (hdecay : η * c.regularization ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ θ : Vec n,
      (adamL2Step {c with regularization := μ} η (initialAdamState θ) (fun _ => 0)).param =
        (adamWStep c η (initialAdamState θ) (fun _ => 0)).param := by
  rintro ⟨μ, heq⟩
  obtain ⟨θ, hθ⟩ := paper_first_step_witness hn c η μ h hlr hdecay
  exact hθ (heq θ)

/-- The source uses separately supplied current decay. Its epsilon corresponds
to paper epsilon `c.epsilon / Real.sqrt (1 - c.beta2)` at the first step;
the source's first-step annealing denominator is one. -/
theorem source_first_step_separation (hn : 0 < n) (c : AdamConfig)
    (learningRateDecay decayCurrent μ : ℝ)
    (h : OrdinaryDomain c learningRateDecay) (hlr : 0 < c.learningRate)
    (hdecay : decayCurrent ≠ 0) :
    (sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
      (initialAdamState (fun _ : Fin n => 1)) (fun _ => 0)).param ≠
      (sourceAdamStep c learningRateDecay decayCurrent true
        (initialAdamState (fun _ : Fin n => 1)) (fun _ => 0)).param ∨
    (sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
      (initialAdamState (fun _ : Fin n => 2)) (fun _ => 0)).param ≠
      (sourceAdamStep c learningRateDecay decayCurrent true
        (initialAdamState (fun _ : Fin n => 2)) (fun _ => 0)).param := by
  let p := paperConfig c learningRateDecay decayCurrent true 0
  have hpε : 0 < p.epsilon :=
    matched_epsilon_pos c p learningRateDecay decayCurrent 1 0 true h
      (paperConfig_conditions c learningRateDecay decayCurrent true 0)
  have hp : OrdinaryDomain p 0 :=
    ⟨h.beta1_nonneg, h.beta1_lt_one, h.beta2_nonneg, h.beta2_lt_one,
      hpε, le_refl 0⟩
  have hplr : 0 < p.learningRate := by
    simpa [p, paperConfig] using hlr
  have hpdecay : 1 * p.regularization ≠ 0 := by
    simpa [p, paperConfig] using hdecay
  have hμ : OrdinaryDomain {c with regularization := μ} learningRateDecay :=
    ⟨h.beta1_nonneg, h.beta1_lt_one, h.beta2_nonneg, h.beta2_lt_one,
      h.epsilon_pos, h.learningRateDecay_nonneg⟩
  have hcoupled (θ : Vec n) :
      sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
        (initialAdamState θ) (fun _ => 0) =
      adamL2Step {p with regularization := μ} 1 (initialAdamState θ) (fun _ => 0) := by
    simpa [p, paperConfig, initialAdamState, adamL2Step] using
      (source_step_eq_transformed {c with regularization := μ}
        learningRateDecay decayCurrent false (initialAdamState θ) (fun _ => 0)
        hμ (initial_secondMoment_nonneg θ))
  have hdecoupled (θ : Vec n) :
      sourceAdamStep c learningRateDecay decayCurrent true (initialAdamState θ) (fun _ => 0) =
        adamWStep p 1 (initialAdamState θ) (fun _ => 0) :=
    source_step_eq_transformed c learningRateDecay decayCurrent true
      (initialAdamState θ) (fun _ => 0) h (initial_secondMoment_nonneg θ)
  rcases paper_first_step_separation hn p 1 μ hp hplr hpdecay with h1 | h2
  · left
    intro heq
    rw [hcoupled, hdecoupled] at heq
    exact h1 heq
  · right
    intro heq
    rw [hcoupled, hdecoupled] at heq
    exact h2 heq

/-- Source arithmetic also supplies a witness for every candidate coefficient. -/
theorem source_first_step_witness (hn : 0 < n) (c : AdamConfig)
    (learningRateDecay decayCurrent μ : ℝ)
    (h : OrdinaryDomain c learningRateDecay) (hlr : 0 < c.learningRate)
    (hdecay : decayCurrent ≠ 0) :
    ∃ θ : Vec n,
      (sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
        (initialAdamState θ) (fun _ => 0)).param ≠
      (sourceAdamStep c learningRateDecay decayCurrent true
        (initialAdamState θ) (fun _ => 0)).param := by
  rcases source_first_step_separation hn c learningRateDecay decayCurrent μ h hlr hdecay
    with h1 | h2
  · exact ⟨fun _ => 1, h1⟩
  · exact ⟨fun _ => 2, h2⟩

/-- Current decay, not the source configuration's unused decoupled L2 field,
is required to be nonzero. The candidate is chosen before the initial vector. -/
theorem source_no_universal_first_step_equality (hn : 0 < n) (c : AdamConfig)
    (learningRateDecay decayCurrent : ℝ)
    (h : OrdinaryDomain c learningRateDecay) (hlr : 0 < c.learningRate)
    (hdecay : decayCurrent ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ θ : Vec n,
      (sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
        (initialAdamState θ) (fun _ => 0)).param =
      (sourceAdamStep c learningRateDecay decayCurrent true
        (initialAdamState θ) (fun _ => 0)).param := by
  rintro ⟨μ, heq⟩
  obtain ⟨θ, hθ⟩ := source_first_step_witness hn c learningRateDecay decayCurrent μ
    h hlr hdecay
  exact hθ (heq θ)

/-- Zero schedule makes the paper parameter maps equal; moments may still differ. -/
theorem paper_zero_schedule_param (c : AdamConfig) (μ : ℝ) (s : AdamState n) (g : Vec n) :
    (adamL2Step {c with regularization := μ} 0 s g).param =
      (adamWStep c 0 s g).param := by
  simp [adamL2Step, adamWStep, adamStep]

/-- The zero initial state and zero input do not separate the paper recurrences. -/
theorem paper_zero_initial_state_coincides (c : AdamConfig) (η μ : ℝ) :
    adamL2Step {c with regularization := μ} η
      (initialAdamState (fun _ : Fin n => 0)) (fun _ => 0) =
    adamWStep c η (initialAdamState (fun _ : Fin n => 0)) (fun _ => 0) := by
  simp [adamL2Step, adamWStep, adamStep, initialAdamState,
    firstMomentUpdate, secondMomentUpdate, adamDirection, biasCorrect]

/-- The same zero-state coincidence holds with separately supplied source decay. -/
theorem source_zero_initial_state_coincides (c : AdamConfig)
    (learningRateDecay decayCurrent μ : ℝ) :
    sourceAdamStep {c with regularization := μ} learningRateDecay decayCurrent false
      (initialAdamState (fun _ : Fin n => 0)) (fun _ => 0) =
    sourceAdamStep c learningRateDecay decayCurrent true
      (initialAdamState (fun _ : Fin n => 0)) (fun _ => 0) := by
  simp [sourceAdamStep, sourceAdamDirection, initialAdamState,
    firstMomentUpdate, secondMomentUpdate]

/-- With zero current decay, candidate L2 coefficient zero gives complete-state
agreement even if the decoupled configuration's regularization field is nonzero. -/
theorem source_zero_decay_coincides (c : AdamConfig) (learningRateDecay : ℝ)
    (s : AdamState n) (g : Vec n) :
    sourceAdamStep {c with regularization := 0} learningRateDecay 0 false s g =
      sourceAdamStep c learningRateDecay 0 true s g := by
  simp [sourceAdamStep, sourceAdamDirection]

/-- Algorithm 2's printed positive learning rate, betas and epsilon satisfy the
ordinary domain. Decay and schedule remain quantified. -/
theorem paper_default_parameters_no_universal_equality (η lam : ℝ)
    (hdecay : η * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ θ : Vec 1,
      (adamL2Step ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, μ⟩ η
        (initialAdamState θ) (fun _ => 0)).param =
      (adamWStep ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, lam⟩ η
        (initialAdamState θ) (fun _ => 0)).param := by
  apply paper_no_universal_first_step_equality (n := 1) (by norm_num)
    ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, lam⟩ η
  · constructor <;> norm_num
  · norm_num
  · exact hdecay

/-- Ordinary positive source parameters also retain the arbitrary-candidate result.
The decoupled configuration's L2 field is zero and current decay is independent. -/
theorem source_default_parameters_no_universal_equality (decayCurrent : ℝ)
    (hdecay : decayCurrent ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ θ : Vec 1,
      (sourceAdamStep ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, μ⟩
        0 decayCurrent false (initialAdamState θ) (fun _ => 0)).param =
      (sourceAdamStep ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, 0⟩
        0 decayCurrent true (initialAdamState θ) (fun _ => 0)).param := by
  apply source_no_universal_first_step_equality (n := 1) (by norm_num)
    ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, 0⟩ 0 decayCurrent
  · constructor <;> norm_num
  · norm_num
  · exact hdecay

end AdamW.AdamInequivalence
