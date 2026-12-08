import AdamW.Optimizer

/-!
Exact-real, complete-state source/paper correspondence.

The correspondence uses explicit coefficient and numerical-domain conditions.
The configurations below are related, not generally identical. No parsing,
native execution, neural-gradient or empirical conclusion is asserted.
-/

noncomputable section

namespace AdamW.AdamSourcePaper

variable {n : ℕ}

/-- Ordinary scalar conditions; no sign condition on the supplied vector is needed. -/
structure OrdinaryDomain (c : AdamConfig) (learningRateDecay : ℝ) : Prop where
  beta1_nonneg : 0 ≤ c.beta1
  beta1_lt_one : c.beta1 < 1
  beta2_nonneg : 0 ≤ c.beta2
  beta2_lt_one : c.beta2 < 1
  epsilon_pos : 0 < c.epsilon
  learningRateDecay_nonneg : 0 ≤ learningRateDecay

/-- Conditions on coefficients, not on an update result. The schedule multiplier
is never divided out. In the coupled branch the supplied current decay is unused. -/
structure CoefficientConditions (c p : AdamConfig)
    (learningRateDecay decayCurrent η : ℝ) (oldStep : ℕ)
    (decoupled : Bool) : Prop where
  beta1_eq : p.beta1 = c.beta1
  beta2_eq : p.beta2 = c.beta2
  epsilon_eq : p.epsilon = c.epsilon / Real.sqrt (1 - c.beta2 ^ (oldStep + 1))
  rate_eq : η * p.learningRate = c.learningRate / (1 + (oldStep : ℝ) * learningRateDecay)
  coupled_regularization : decoupled = false → p.regularization = c.regularization
  decoupled_decay : decoupled = true → η * p.regularization = decayCurrent

/-- One explicit transformation, using paper multiplier one. Betas are unchanged;
coupled regularization is retained and decoupled regularization is current decay. -/
def paperConfig (c : AdamConfig) (learningRateDecay decayCurrent : ℝ)
    (decoupled : Bool) (oldStep : ℕ) : AdamConfig :=
  { c with
    learningRate := c.learningRate / (1 + (oldStep : ℝ) * learningRateDecay)
    epsilon := c.epsilon / Real.sqrt (1 - c.beta2 ^ (oldStep + 1))
    regularization := if decoupled then decayCurrent else c.regularization }

theorem paperConfig_conditions (c : AdamConfig) (learningRateDecay decayCurrent : ℝ)
    (decoupled : Bool) (oldStep : ℕ) :
    CoefficientConditions c (paperConfig c learningRateDecay decayCurrent decoupled oldStep)
      learningRateDecay decayCurrent 1 oldStep decoupled := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [paperConfig]
  · intro hd
    simp [paperConfig, hd]
  · intro hd
    simp [paperConfig, hd]

theorem ordinary_rate_denominator_pos (c : AdamConfig) (learningRateDecay : ℝ)
    (h : OrdinaryDomain c learningRateDecay) (oldStep : ℕ) :
    0 < 1 + (oldStep : ℝ) * learningRateDecay := by
  have hm : 0 ≤ (oldStep : ℝ) * learningRateDecay :=
    mul_nonneg (Nat.cast_nonneg _) h.learningRateDecay_nonneg
  linarith

theorem matched_epsilon_pos (c p : AdamConfig)
    (learningRateDecay decayCurrent η : ℝ) (oldStep : ℕ) (decoupled : Bool)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η oldStep decoupled) :
    0 < p.epsilon := by
  rw [hc.epsilon_eq]
  exact div_pos h.epsilon_pos (Real.sqrt_pos.2
    (bias_denominator_pos c.beta2 h.beta2_nonneg h.beta2_lt_one oldStep))

/-- The existing scalar identity lifted to all coordinates, with explicit schedule matching. -/
theorem direction_eq (c p : AdamConfig) (learningRateDecay decayCurrent η : ℝ)
    (oldStep : ℕ) (decoupled : Bool) (m v : Vec n)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η oldStep decoupled)
    (hv : ∀ i, 0 ≤ v i) :
    sourceAdamDirection c learningRateDecay oldStep m v =
      fun i => η * adamDirection p (oldStep + 1) m v i := by
  funext i
  unfold sourceAdamDirection adamDirection biasCorrect
  rw [hc.beta1_eq, hc.beta2_eq, hc.epsilon_eq]
  rw [source_direction_as_corrected
    (c.learningRate / (1 + (oldStep : ℝ) * learningRateDecay))
    (1 - c.beta1 ^ (oldStep + 1)) (1 - c.beta2 ^ (oldStep + 1))
    (m i) (v i) c.epsilon
    (ne_of_gt (bias_denominator_pos c.beta1 h.beta1_nonneg h.beta1_lt_one oldStep))
    (bias_denominator_pos c.beta2 h.beta2_nonneg h.beta2_lt_one oldStep) (hv i)]
  rw [← hc.rate_eq]
  ring

theorem source_step_secondMoment_nonneg (c : AdamConfig)
    (learningRateDecay decayCurrent : ℝ) (decoupled : Bool)
    (s : AdamState n) (g : Vec n) (hβ0 : 0 ≤ c.beta2) (hβ1 : c.beta2 ≤ 1)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    ∀ i, 0 ≤ (sourceAdamStep c learningRateDecay decayCurrent decoupled s g).secondMoment i := by
  exact secondMomentUpdate_nonneg c.beta2 hβ0 hβ1 _ _ hv

/-- Equality of the counter, parameters and both uncorrected moment vectors. -/
theorem source_step_eq_paper (c p : AdamConfig) (learningRateDecay decayCurrent η : ℝ)
    (decoupled : Bool) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η s.step decoupled)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    sourceAdamStep c learningRateDecay decayCurrent decoupled s g =
      adamStep p η decoupled s g := by
  let u : Vec n := if decoupled then g else fun i => g i + c.regularization * s.param i
  let m := firstMomentUpdate c.beta1 s.firstMoment u
  let v := secondMomentUpdate c.beta2 s.secondMoment u
  have hu : (if decoupled then g else fun i => g i + p.regularization * s.param i) = u := by
    cases hd : decoupled with
    | false => simp [u, hd, hc.coupled_regularization hd]
    | true => simp [u, hd]
  have hv' : ∀ i, 0 ≤ v i :=
    secondMomentUpdate_nonneg c.beta2 h.beta2_nonneg h.beta2_lt_one.le _ _ hv
  have hd := direction_eq c p learningRateDecay decayCurrent η s.step decoupled m v h hc hv'
  have hp :
      (fun i => (s.param i - sourceAdamDirection c learningRateDecay s.step m v i) -
        if decoupled then decayCurrent * s.param i else 0) =
      (fun i => s.param i - η * (adamDirection p (s.step + 1) m v i +
        if decoupled then p.regularization * s.param i else 0)) := by
    funext i
    rw [hd]
    cases hb : decoupled with
    | false => simp
    | true =>
      simp only [↓reduceIte]
      rw [← hc.decoupled_decay hb]
      ring
  unfold sourceAdamStep adamStep
  simp only [hu, hc.beta1_eq, hc.beta2_eq]
  exact congrArg (fun θ : Vec n => AdamState.mk (s.step + 1) θ m v) hp

theorem source_coupled_eq_adamL2Step (c p : AdamConfig)
    (learningRateDecay decayCurrent η : ℝ) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η s.step false)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    sourceAdamStep c learningRateDecay decayCurrent false s g = adamL2Step p η s g :=
  source_step_eq_paper c p learningRateDecay decayCurrent η false s g h hc hv

theorem source_decoupled_eq_adamWStep (c p : AdamConfig)
    (learningRateDecay decayCurrent η : ℝ) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η s.step true)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    sourceAdamStep c learningRateDecay decayCurrent true s g = adamWStep p η s g :=
  source_step_eq_paper c p learningRateDecay decayCurrent η true s g h hc hv

theorem source_step_eq_transformed (c : AdamConfig) (learningRateDecay decayCurrent : ℝ)
    (decoupled : Bool) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c learningRateDecay) (hv : ∀ i, 0 ≤ s.secondMoment i) :
    sourceAdamStep c learningRateDecay decayCurrent decoupled s g =
      adamStep (paperConfig c learningRateDecay decayCurrent decoupled s.step) 1 decoupled s g :=
  source_step_eq_paper c _ learningRateDecay decayCurrent 1 decoupled s g h
    (paperConfig_conditions c learningRateDecay decayCurrent decoupled s.step) hv

/-- Positive denominators for the source step and its matched corrected-moment expression. -/
theorem step_domains (c p : AdamConfig) (learningRateDecay decayCurrent η : ℝ)
    (decoupled : Bool) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c learningRateDecay)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent η s.step decoupled)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    0 < 1 + (s.step : ℝ) * learningRateDecay ∧
    0 < 1 - c.beta1 ^ (s.step + 1) ∧
    0 < 1 - c.beta2 ^ (s.step + 1) ∧
    ∀ i, 0 ≤ (sourceAdamStep c learningRateDecay decayCurrent decoupled s g).secondMoment i ∧
      0 < Real.sqrt ((sourceAdamStep c learningRateDecay decayCurrent decoupled s g).secondMoment i)
        + c.epsilon ∧
      0 < Real.sqrt (biasCorrect p.beta2 (s.step + 1)
        (sourceAdamStep c learningRateDecay decayCurrent decoupled s g).secondMoment i) + p.epsilon := by
  refine ⟨ordinary_rate_denominator_pos c learningRateDecay h s.step,
    bias_denominator_pos c.beta1 h.beta1_nonneg h.beta1_lt_one s.step,
    bias_denominator_pos c.beta2 h.beta2_nonneg h.beta2_lt_one s.step, ?_⟩
  intro i
  refine ⟨source_step_secondMoment_nonneg c learningRateDecay decayCurrent decoupled s g
    h.beta2_nonneg h.beta2_lt_one.le hv i, ?_, ?_⟩
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) h.epsilon_pos
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (matched_epsilon_pos c p learningRateDecay decayCurrent η s.step decoupled h hc)

/-- A zero schedule is retained. These are consequences of coefficient matching,
not assertions that the moments stop changing. -/
theorem zero_schedule_coefficients (c p : AdamConfig)
    (learningRateDecay decayCurrent : ℝ) (oldStep : ℕ) (decoupled : Bool)
    (hc : CoefficientConditions c p learningRateDecay decayCurrent 0 oldStep decoupled) :
    c.learningRate / (1 + (oldStep : ℝ) * learningRateDecay) = 0 ∧
    (decoupled = true → decayCurrent = 0) := by
  constructor
  · simpa only [zero_mul] using hc.rate_eq.symm
  · intro hd
    simpa only [zero_mul] using (hc.decoupled_decay hd).symm

/-- The existing iteration interface, on the unchanged shared state type.
The supplied input is evaluated at the current state, independently on each side. -/
def sourceRun (c : ℕ → AdamConfig) (learningRateDecay decayCurrent : ℕ → ℝ)
    (decoupled : Bool) (input : ℕ → AdamState n → Vec n) (initial : AdamState n) :
    ℕ → AdamState n :=
  trajectory (fun k s => sourceAdamStep (c k) (learningRateDecay k) (decayCurrent k)
    decoupled s (input k s)) initial

def paperRun (p : ℕ → AdamConfig) (η : ℕ → ℝ)
    (decoupled : Bool) (input : ℕ → AdamState n → Vec n) (initial : AdamState n) :
    ℕ → AdamState n :=
  trajectory (fun k s => adamStep (p k) (η k) decoupled s (input k s)) initial

/-- Only initial nonnegativity and per-step coefficient/domain hypotheses are assumed.
State equality, both counters and nonnegativity at every prefix are conclusions. -/
theorem finite_run_correspondence (c p : ℕ → AdamConfig)
    (learningRateDecay decayCurrent η : ℕ → ℝ) (decoupled : Bool)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (N : ℕ)
    (h : ∀ k, k < N → OrdinaryDomain (c k) (learningRateDecay k))
    (hc : ∀ k, k < N → CoefficientConditions (c k) (p k)
      (learningRateDecay k) (decayCurrent k) (η k) (initial.step + k) decoupled)
    (hv : ∀ i, 0 ≤ initial.secondMoment i) :
    ∀ k, k ≤ N →
      sourceRun c learningRateDecay decayCurrent decoupled input initial k =
        paperRun p η decoupled input initial k ∧
      (sourceRun c learningRateDecay decayCurrent decoupled input initial k).step = initial.step + k ∧
      (paperRun p η decoupled input initial k).step = initial.step + k ∧
      ∀ i, 0 ≤ (sourceRun c learningRateDecay decayCurrent decoupled input initial k).secondMoment i := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨rfl, by simp [sourceRun, trajectory], by simp [paperRun, trajectory], hv⟩
  | succ k ih =>
    intro hk
    have hkN : k < N := by omega
    rcases ih (by omega) with ⟨heq, hs, hp, hvk⟩
    have hck : CoefficientConditions (c k) (p k) (learningRateDecay k) (decayCurrent k) (η k)
        (sourceRun c learningRateDecay decayCurrent decoupled input initial k).step decoupled := by
      rw [hs]
      exact hc k hkN
    have hone := source_step_eq_paper (c k) (p k) (learningRateDecay k) (decayCurrent k) (η k)
      decoupled (sourceRun c learningRateDecay decayCurrent decoupled input initial k)
      (input k (sourceRun c learningRateDecay decayCurrent decoupled input initial k))
      (h k hkN) hck hvk
    have heq' : sourceRun c learningRateDecay decayCurrent decoupled input initial (k + 1) =
        paperRun p η decoupled input initial (k + 1) := by
      change sourceAdamStep (c k) (learningRateDecay k) (decayCurrent k) decoupled
        (sourceRun c learningRateDecay decayCurrent decoupled input initial k)
        (input k (sourceRun c learningRateDecay decayCurrent decoupled input initial k)) =
        adamStep (p k) (η k) decoupled (paperRun p η decoupled input initial k)
          (input k (paperRun p η decoupled input initial k))
      rw [hone, heq]
    have hs' : (sourceRun c learningRateDecay decayCurrent decoupled input initial (k + 1)).step =
        initial.step + (k + 1) := by
      change (sourceRun c learningRateDecay decayCurrent decoupled input initial k).step + 1 =
        initial.step + (k + 1)
      rw [hs]
      omega
    have hv' := source_step_secondMoment_nonneg (c k) (learningRateDecay k) (decayCurrent k)
      decoupled (sourceRun c learningRateDecay decayCurrent decoupled input initial k)
      (input k (sourceRun c learningRateDecay decayCurrent decoupled input initial k))
      (h k hkN).beta2_nonneg (h k hkN).beta2_lt_one.le hvk
    refine ⟨heq', hs', ?_, hv'⟩
    rw [← heq']
    exact hs'

/-- The concrete per-step transformation supplies every matching condition.
Its counter argument is initial.step + k, derived rather than assumed along the run. -/
theorem transformed_run_correspondence (c : ℕ → AdamConfig)
    (learningRateDecay decayCurrent : ℕ → ℝ) (decoupled : Bool)
    (input : ℕ → AdamState n → Vec n) (initial : AdamState n) (N : ℕ)
    (h : ∀ k, k < N → OrdinaryDomain (c k) (learningRateDecay k))
    (hv : ∀ i, 0 ≤ initial.secondMoment i) :
    let p := fun k => paperConfig (c k) (learningRateDecay k) (decayCurrent k)
      decoupled (initial.step + k)
    ∀ k, k ≤ N →
      sourceRun c learningRateDecay decayCurrent decoupled input initial k =
        paperRun p (fun _ => 1) decoupled input initial k ∧
      (sourceRun c learningRateDecay decayCurrent decoupled input initial k).step = initial.step + k ∧
      (paperRun p (fun _ => 1) decoupled input initial k).step = initial.step + k ∧
      ∀ i, 0 ≤ (sourceRun c learningRateDecay decayCurrent decoupled input initial k).secondMoment i := by
  dsimp only
  apply finite_run_correspondence c _ learningRateDecay decayCurrent (fun _ => 1)
    decoupled input initial N h
  · intro k _
    exact paperConfig_conditions (c k) (learningRateDecay k) (decayCurrent k)
      decoupled (initial.step + k)
  · exact hv

theorem initial_secondMoment_nonneg (θ : Vec n) :
    ∀ i, 0 ≤ (initialAdamState θ).secondMoment i := by
  intro i
  exact le_refl 0

/-- With beta2 zero there is no epsilon rescaling. For zero annealing and
multiplier one, unchanged configurations agree when decoupled decay is matched. -/
theorem beta2_zero_same_configuration (c : AdamConfig) (decayCurrent : ℝ)
    (decoupled : Bool) (s : AdamState n) (g : Vec n)
    (h : OrdinaryDomain c 0) (hβ : c.beta2 = 0)
    (hdecay : decoupled = true → decayCurrent = c.regularization)
    (hv : ∀ i, 0 ≤ s.secondMoment i) :
    sourceAdamStep c 0 decayCurrent decoupled s g = adamStep c 1 decoupled s g := by
  apply source_step_eq_paper c c 0 decayCurrent 1 decoupled s g h _ hv
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [hβ]
  · simp
  · intro _
    rfl
  · intro hd
    simpa only [one_mul] using (hdecay hd).symm

/-- Zero learning rate can give complete-state agreement despite different epsilon
conventions. The moments still update; the decay terms must still match. -/
theorem zero_learningRate_same_configuration (c : AdamConfig)
    (learningRateDecay decayCurrent η : ℝ) (decoupled : Bool) (s : AdamState n) (g : Vec n)
    (hlr : c.learningRate = 0)
    (hdecay : decoupled = true → decayCurrent = η * c.regularization) :
    sourceAdamStep c learningRateDecay decayCurrent decoupled s g = adamStep c η decoupled s g := by
  cases hd : decoupled with
  | false => simp [sourceAdamStep, adamStep, sourceAdamDirection, adamDirection, hlr]
  | true => simp [sourceAdamStep, adamStep, sourceAdamDirection, adamDirection,
      hlr, hdecay hd, mul_assoc]

namespace PositiveEpsilonExample

def config : AdamConfig := ⟨1, 0, 3 / 4, 1, 0⟩

def initial : AdamState 1 := initialAdamState (fun _ => 0)

theorem ordinary_domain : OrdinaryDomain config 0 := by
  constructor <;> norm_num [config]

private theorem sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_four : Real.sqrt (4 : ℝ) = 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

/-- Both branches coincide in this example because both decay coefficients are zero. -/
theorem source_state (decoupled : Bool) :
    sourceAdamStep config 0 0 decoupled initial (fun _ => 2) =
      ⟨1, fun _ => -(1 / 2), fun _ => 2, fun _ => 1⟩ := by
  cases decoupled <;>
    norm_num [sourceAdamStep, sourceAdamDirection, config, initial, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, sqrt_quarter]
  all_goals constructor <;> funext i <;> norm_num [firstMomentUpdate, secondMomentUpdate]

theorem paper_state (decoupled : Bool) :
    adamStep config 1 decoupled initial (fun _ => 2) =
      ⟨1, fun _ => -(2 / 3), fun _ => 2, fun _ => 1⟩ := by
  cases decoupled <;>
    norm_num [adamStep, adamDirection, biasCorrect, config, initial, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, sqrt_four]
  all_goals constructor <;> funext i <;> norm_num [firstMomentUpdate, secondMomentUpdate]

/-- An update-map counterexample, not a statement that all trajectories differ. -/
theorem unchanged_configuration_ne (decoupled : Bool) :
    sourceAdamStep config 0 0 decoupled initial (fun _ => 2) ≠
      adamStep config 1 decoupled initial (fun _ => 2) := by
  rw [source_state, paper_state]
  intro heq
  have hp := congrArg (fun s : AdamState 1 => s.param 0) heq
  norm_num at hp

end PositiveEpsilonExample

end AdamW.AdamSourcePaper
