import AdamW.ShrinkageMonotonicity

/-!
Concrete instances for `AdamW.ShrinkageMonotonicity`. They show that the hypotheses of the
monotonicity statements hold with strict conclusions, exhibit equality cases, refute the
conclusions when a sign, positivity or bias-correction hypothesis is dropped, separate the
coefficient from the actual change of magnitude when a supplied vector is present, compare
learning-rate conventions for decoupled decay, and evaluate two-step runs of the existing
recurrence showing that the first-step statements do not describe historical states. All
values are exact reals computed from the existing definitions.
-/

noncomputable section

namespace AdamW.ShrinkageMonotonicity.Checks

/-! ## Fixed positive diagonal scales -/

theorem fixed_values : fixedL2Coeff 1 1 2 = 1 / 2 ∧ fixedL2Coeff 1 1 4 = 1 / 4 := by
  norm_num [fixedL2Coeff]

/-- Positive numerator and scales `2 < 4`: the hypotheses of the strict statement hold. -/
theorem fixed_strict_instance : fixedL2Coeff 1 1 4 < fixedL2Coeff 1 1 2 :=
  fixedL2Coeff_strictAnti 1 1 (by norm_num) (by norm_num) (by norm_num)

/-- Zero numerator: different scales give equal coefficients, so strictness needs a
positive numerator. -/
theorem fixed_zero_numerator_equal : fixedL2Coeff 0 1 1 = fixedL2Coeff 0 1 2 := by
  norm_num [fixedL2Coeff]

/-- Negative numerator: the coefficient increases with the scale. -/
theorem fixed_negative_numerator : fixedL2Coeff (-1) 1 1 < fixedL2Coeff (-1) 1 2 := by
  norm_num [fixedL2Coeff]

/-- A negative smaller scale: the order is reversed across the sign change. -/
theorem fixed_negative_scale : fixedL2Coeff 1 1 (-1) < fixedL2Coeff 1 1 1 := by
  norm_num [fixedL2Coeff]

def scales : Vec 2 := ![2, 4]

/-- The existing L2 map with scales `2, 4`, `α = μ = 1`, parameters `1, 1` and the
supplied vector `-2, 0`. -/
def pushedUpdate : Vec 2 := preconditionedL2 1 1 (fun k => (scales k)⁻¹) ![1, 1] ![-2, 0]

theorem pushedUpdate_values : pushedUpdate 0 = 3 / 2 ∧ pushedUpdate 1 = 3 / 4 := by
  constructor <;> norm_num [pushedUpdate, preconditionedL2, scales]

/-- With a supplied vector, the coordinate with the larger coefficient grows in magnitude
and ends with the larger magnitude. The coefficient is not the change of magnitude. -/
theorem fixed_supplied_vector_counterexample :
    fixedL2Coeff 1 1 (scales 1) < fixedL2Coeff 1 1 (scales 0) ∧
      |(![1, 1] : Vec 2) 0| < |pushedUpdate 0| ∧ |pushedUpdate 1| < |pushedUpdate 0| := by
  obtain ⟨h0, h1⟩ := pushedUpdate_values
  rw [h0, h1]
  norm_num [fixedL2Coeff, scales]

def overshootScales : Vec 2 := ![1, 2]

/-- `α = 2`, `μ = 1`, zero supplied vector: coefficients `2` and `1`. -/
def overshootUpdate : Vec 2 :=
  preconditionedL2 2 1 (fun k => (overshootScales k)⁻¹) ![1, 1] (fun _ => 0)

/-- Overshoot at the smaller scale: the coordinate with the larger scale ends with the
smaller magnitude, so `abs_preconditionedL2_inv_zero_le` needs `fixedL2Coeff ≤ 1`. -/
theorem fixed_overshoot_counterexample :
    overshootScales 0 < overshootScales 1 ∧ fixedL2Coeff 2 1 (overshootScales 0) = 2 ∧
      fixedL2Coeff 2 1 (overshootScales 1) = 1 ∧
      overshootUpdate 0 = -1 ∧ overshootUpdate 1 = 0 ∧
      |overshootUpdate 1| < |overshootUpdate 0| := by
  have h0 : overshootUpdate 0 = -1 := by
    norm_num [overshootUpdate, preconditionedL2, overshootScales]
  have h1 : overshootUpdate 1 = 0 := by
    norm_num [overshootUpdate, preconditionedL2, overshootScales]
  rw [h0, h1]
  norm_num [fixedL2Coeff, overshootScales]

def opposite : Vec 2 := ![1, -1]

/-- Equal magnitudes of opposite sign satisfy the hypotheses of the magnitude order. -/
theorem fixed_magnitude_instance :
    |preconditionedL2 1 1 (fun k => (scales k)⁻¹) opposite (fun _ => 0) 0| ≤
      |preconditionedL2 1 1 (fun k => (scales k)⁻¹) opposite (fun _ => 0) 1| :=
  abs_preconditionedL2_inv_zero_le 1 1 (by norm_num) scales opposite
    (by norm_num [scales]) (by norm_num [scales]) (by norm_num [opposite])
    (by norm_num [fixedL2Coeff, scales])

def matchedScales : Vec 2 := ![1 / 2, 4]

/-- Proposition 1 matching `μ = λ / α` with `α = 2`, `λ = 1/4`. -/
def matchedL2Update : Vec 2 :=
  preconditionedL2 2 ((1 / 4) / 2) (fun k => (matchedScales k)⁻¹) ![1, 1] (fun _ => 0)

def matchedDecayUpdate : Vec 2 :=
  preconditionedWD 2 (1 / 4) (fun k => (matchedScales k)⁻¹) ![1, 1] (fun _ => 0)

theorem matched_update_values :
    matchedL2Update 0 = 1 / 2 ∧ matchedL2Update 1 = 15 / 16 ∧
      matchedDecayUpdate 0 = 3 / 4 ∧ matchedDecayUpdate 1 = 3 / 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [matchedL2Update, matchedDecayUpdate, preconditionedL2, preconditionedWD,
      matchedScales]

/-- Under the matching, decoupled decay is weaker than the L2 term at scale `1/2` and
stronger at scale `4`, both for the coefficients and for the actual updates. -/
theorem matched_convention_both_orders :
    (1 / 4 : ℝ) < fixedL2Coeff 2 ((1 / 4) / 2) (matchedScales 0) ∧
      fixedL2Coeff 2 ((1 / 4) / 2) (matchedScales 1) < 1 / 4 ∧
      matchedL2Update 0 < matchedDecayUpdate 0 ∧ matchedDecayUpdate 1 < matchedL2Update 1 := by
  obtain ⟨hl0, hl1, hd0, hd1⟩ := matched_update_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (matched_lt_fixedL2Coeff_iff 2 (1 / 4) (by norm_num) (by norm_num)
      (by norm_num [matchedScales])).mpr (by norm_num [matchedScales])
  · exact (matched_fixedL2Coeff_lt_iff 2 (1 / 4) (by norm_num) (by norm_num)
      (by norm_num [matchedScales])).mpr (by norm_num [matchedScales])
  · rw [hl0, hd0]
    norm_num
  · rw [hl1, hd1]
    norm_num

/-! ## First step of Algorithm 2 -/

/-- `α = 1`, `β₁ = β₂ = 1/2`, `ε = 1`, `λ = 1`. -/
def unitConfig : AdamConfig := ⟨1, 1 / 2, 1 / 2, 1, 1⟩

def unitInitial : Vec 2 := ![1, 3]

/-- Direct evaluation of the existing recurrence, independent of the factorization:
relative decreases `1/2` and `1/4`. -/
theorem unit_first_step_values :
    (adamL2Step unitConfig 1 (initialAdamState unitInitial) (fun _ => 0)).param 0 = 1 / 2 ∧
      (adamL2Step unitConfig 1 (initialAdamState unitInitial) (fun _ => 0)).param 1 =
        9 / 4 := by
  constructor <;>
    norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, unitConfig, unitInitial]

/-- The hypotheses of the strict relative-decrease order hold for `θ = (1, 3)`. -/
theorem unit_relative_decrease_strict :
    (unitInitial 1 -
        (adamL2Step unitConfig 1 (initialAdamState unitInitial) (fun _ => 0)).param 1) /
        unitInitial 1 <
      (unitInitial 0 -
        (adamL2Step unitConfig 1 (initialAdamState unitInitial) (fun _ => 0)).param 0) /
        unitInitial 0 :=
  adamL2_first_step_relative_decrease_strictAnti unitConfig 1 unitInitial
    (by norm_num [unitConfig]) (by norm_num [unitConfig]) (by norm_num [unitConfig])
    (by norm_num [unitConfig]) (by norm_num [unitInitial]) (by norm_num [unitInitial])
    (by norm_num [unitInitial])

/-- Equal magnitudes give equal coefficients. -/
theorem unit_equal_magnitudes :
    firstStepL2Coeff unitConfig 1 2 = firstStepL2Coeff unitConfig 1 (-2) :=
  firstStepL2Coeff_congr_abs unitConfig 1 (by norm_num)

/-- Zero regularization: the coefficient vanishes at different magnitudes, so strictness
needs a positive numerator. -/
theorem zero_regularization_vanishes :
    firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 1, 0⟩ 1 1 = 0 ∧
      firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 1, 0⟩ 1 3 = 0 := by
  norm_num [firstStepL2Coeff]

/-- Negative regularization, so `η * α * λ < 0`: the coefficient increases with the
magnitude. -/
theorem negative_numerator_counterexample :
    firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 1, -1⟩ 1 0 <
      firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 1, -1⟩ 1 1 := by
  norm_num [firstStepL2Coeff]

/-- Negative `ε`: the order fails between magnitudes `1/2` and `2`. -/
theorem negative_epsilon_counterexample :
    firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, -1, 1⟩ 1 (1 / 2) <
      firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, -1, 1⟩ 1 2 := by
  norm_num [firstStepL2Coeff]

/-- Zero `ε`: at `x = 0` the denominator vanishes and the value is the division-by-zero
convention `0`, below the value `1` at `x = 1`. -/
theorem zero_epsilon_counterexample :
    firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 0, 1⟩ 1 0 <
      firstStepL2Coeff ⟨1, 1 / 2, 1 / 2, 0, 1⟩ 1 1 := by
  norm_num [firstStepL2Coeff]

/-- `β₁ = 1`. -/
def frozenConfig : AdamConfig := ⟨1, 1, 1 / 2, 1, 1⟩

/-- With `β₁ = 1` the first moment and its correction vanish, so the first step leaves
the parameter `1` unchanged, whereas the coefficient formula would give `1/2`. -/
theorem beta1_one_counterexample :
    (adamL2Step frozenConfig 1 (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param 0 =
        1 ∧
      (1 - firstStepL2Coeff frozenConfig 1 1) * 1 = 1 / 2 := by
  constructor
  · norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, frozenConfig]
  · norm_num [firstStepL2Coeff, frozenConfig]

/-- `β₂ = 1`. -/
def flatConfig : AdamConfig := ⟨1, 1 / 2, 1, 1, 1⟩

/-- With `β₂ = 1` and `η = 1/2` the second-moment term `(1 - β₂) u²` vanishes; both
coordinates of `θ = (1, 3)` lose the same fraction `1/2`, and the strict order in the
magnitude fails. -/
theorem beta2_one_counterexample :
    (adamL2Step flatConfig (1 / 2) (initialAdamState unitInitial) (fun _ => 0)).param 0 =
        1 / 2 ∧
      (adamL2Step flatConfig (1 / 2) (initialAdamState unitInitial) (fun _ => 0)).param 1 =
        3 / 2 := by
  constructor <;>
    norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, flatConfig, unitInitial]

/-- A nonzero supplied vector: the joint first step from parameter `1` gives `1/3`,
whereas the zero-vector step and the zero-regularization step each decrease the
parameter by `1/2`. The decreases do not add, so the coefficient does not describe the
regularization effect when a supplied vector is present. -/
theorem supplied_vector_not_additive :
    (adamL2Step unitConfig 1 (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 1)).param 0 =
        1 / 3 ∧
      (adamL2Step unitConfig 1 (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param 0 =
        1 / 2 ∧
      (adamL2Step {unitConfig with regularization := 0} 1
          (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 1)).param 0 = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, unitConfig]

/-! ## Decoupled decay and learning-rate conventions -/

/-- Algorithm 2's printed `α`, `β₁`, `β₂`, `ε`, with `λ = 1/1000`. -/
def paperDefaultConfig : AdamConfig := ⟨1 / 1000, 9 / 10, 999 / 1000, 1 / 100000000, 1 / 1000⟩

/-- With the same `λ` in both branches, the first-step L2 coefficient exceeds the decoupled
coefficient at `x = 1/2` and is below it at `x = 2`. -/
theorem paper_defaults_order_depends_on_magnitude :
    1 * paperDefaultConfig.regularization < firstStepL2Coeff paperDefaultConfig 1 (1 / 2) ∧
      firstStepL2Coeff paperDefaultConfig 1 2 < 1 * paperDefaultConfig.regularization := by
  constructor
  · exact (decoupled_lt_firstStepL2Coeff_iff paperDefaultConfig 1 (1 / 2) (by norm_num)
      (by norm_num [paperDefaultConfig]) (by norm_num [paperDefaultConfig])).mpr
      (by norm_num [paperDefaultConfig])
  · exact (firstStepL2Coeff_lt_decoupled_iff paperDefaultConfig 1 2 (by norm_num)
      (by norm_num [paperDefaultConfig]) (by norm_num [paperDefaultConfig])).mpr
      (by norm_num [paperDefaultConfig])

/-- `α = 2`, `β₁ = β₂ = 1/2`, `ε = 1/4`, `λ = 1`. -/
def comparisonConfig : AdamConfig := ⟨2, 1 / 2, 1 / 2, 1 / 4, 1⟩

def comparisonInitial : Vec 2 := ![1, 2]

/-- Coupled L2 first step with schedule multiplier `1/8`. -/
theorem comparison_l2_values :
    (adamL2Step comparisonConfig (1 / 8) (initialAdamState comparisonInitial)
        (fun _ => 0)).param 0 = 4 / 5 ∧
      (adamL2Step comparisonConfig (1 / 8) (initialAdamState comparisonInitial)
        (fun _ => 0)).param 1 = 16 / 9 := by
  constructor <;>
    norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, comparisonConfig, comparisonInitial]

/-- Algorithm 2's decoupled first step with the same configuration: factor `7/8`. -/
theorem comparison_decoupled_values :
    (adamWStep comparisonConfig (1 / 8) (initialAdamState comparisonInitial)
        (fun _ => 0)).param 0 = 7 / 8 ∧
      (adamWStep comparisonConfig (1 / 8) (initialAdamState comparisonInitial)
        (fun _ => 0)).param 1 = 7 / 4 := by
  constructor <;>
    norm_num [adamWStep, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, comparisonConfig, comparisonInitial]

/-- The decoupled step whose coefficient is multiplied by the base learning rate:
factor `3/4`. -/
theorem comparison_scaled_values :
    (adamWStep {comparisonConfig with
        regularization := comparisonConfig.learningRate * comparisonConfig.regularization}
        (1 / 8) (initialAdamState comparisonInitial) (fun _ => 0)).param 0 = 3 / 4 ∧
      (adamWStep {comparisonConfig with
        regularization := comparisonConfig.learningRate * comparisonConfig.regularization}
        (1 / 8) (initialAdamState comparisonInitial) (fun _ => 0)).param 1 = 3 / 2 := by
  constructor <;>
    norm_num [adamWStep, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, comparisonConfig, comparisonInitial]

/-- At `x = 1` the L2 coefficient lies strictly between the decoupled coefficient of
Algorithm 2 and the learning-rate-scaled decoupled coefficient: the comparison depends on
the convention. -/
theorem comparison_conventions_at_one :
    (1 / 8) * comparisonConfig.regularization < firstStepL2Coeff comparisonConfig (1 / 8) 1 ∧
      firstStepL2Coeff comparisonConfig (1 / 8) 1 <
        (1 / 8) * (comparisonConfig.learningRate * comparisonConfig.regularization) := by
  constructor
  · exact (decoupled_lt_firstStepL2Coeff_iff comparisonConfig (1 / 8) 1 (by norm_num)
      (by norm_num [comparisonConfig]) (by norm_num [comparisonConfig])).mpr
      (by norm_num [comparisonConfig])
  · exact (firstStepL2Coeff_lt_scaled_iff comparisonConfig (1 / 8) 1 (by norm_num)
      (by norm_num [comparisonConfig]) (by norm_num [comparisonConfig])).mpr
      (by norm_num [comparisonConfig])

/-- `|λ x| + ε = α` at `x = 7/4`: both first steps return `49/32`. -/
theorem comparison_threshold_equal :
    (adamL2Step comparisonConfig (1 / 8) (initialAdamState (fun _ : Fin 1 => 7 / 4))
        (fun _ => 0)).param 0 = 49 / 32 ∧
      (adamWStep comparisonConfig (1 / 8) (initialAdamState (fun _ : Fin 1 => 7 / 4))
        (fun _ => 0)).param 0 = 49 / 32 := by
  constructor
  · norm_num [adamL2Step, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, comparisonConfig]
  · norm_num [adamWStep, adamStep, adamDirection, biasCorrect, initialAdamState,
      firstMomentUpdate, secondMomentUpdate, comparisonConfig]

/-! ## Historical states: the first-step statements do not extend -/

/-- `α = 1`, `β₁ = 1/2`, `β₂ = 0`, `ε = 1`, `λ = 1`. -/
def growthConfig : AdamConfig := ⟨1, 1 / 2, 0, 1, 1⟩

/-- One coupled step from parameter `0` with supplied vector `3`. -/
def growthAfterFirst : AdamState 1 :=
  adamL2Step growthConfig 1 (initialAdamState (fun _ => 0)) (fun _ => 3)

/-- The next coupled step, with the zero supplied vector. -/
def growthAfterSecond : AdamState 1 :=
  adamL2Step growthConfig 1 growthAfterFirst (fun _ => 0)

theorem growthAfterFirst_values :
    growthAfterFirst.step = 1 ∧ growthAfterFirst.param 0 = -(3 / 4) ∧
      growthAfterFirst.firstMoment 0 = 3 / 2 ∧ growthAfterFirst.secondMoment 0 = 9 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;>
    norm_num [growthAfterFirst, growthConfig, adamL2Step, adamStep, adamDirection,
      biasCorrect, initialAdamState, firstMomentUpdate, secondMomentUpdate]

theorem growthAfterSecond_param : growthAfterSecond.param 0 = -(29 / 28) := by
  obtain ⟨hs, hp, hm, hv⟩ := growthAfterFirst_values
  norm_num [growthAfterSecond, growthConfig, adamL2Step, adamStep, adamDirection,
    biasCorrect, initialAdamState, firstMomentUpdate, secondMomentUpdate, hs, hp, hm, hv]

/-- With positive `λ` and the zero current supplied vector, the coupled step from this
reachable state increases the magnitude. The first-step formula applied to the current
parameter gives `-9/28`, not the actual `-29/28`. -/
theorem history_growth_counterexample :
    0 < growthConfig.regularization ∧
      |growthAfterFirst.param 0| < |growthAfterSecond.param 0| ∧
      (1 - firstStepL2Coeff growthConfig 1 (growthAfterFirst.param 0)) *
          growthAfterFirst.param 0 = -(9 / 28) ∧
      growthAfterSecond.param 0 ≠ -(9 / 28) := by
  obtain ⟨_, hp, _, _⟩ := growthAfterFirst_values
  rw [growthAfterSecond_param, hp]
  norm_num [growthConfig, firstStepL2Coeff]

/-- `α = 1`, `β₁ = β₂ = 1/2`, `ε = 1`, `λ = 1`. -/
def historyConfig : AdamConfig := ⟨1, 1 / 2, 1 / 2, 1, 1⟩

def historyInitial : Vec 2 := ![11 / 6, 3 / 2]

def historyInput : Vec 2 := ![19 / 6, -(1 / 2)]

/-- One coupled step with a nonzero supplied vector. -/
def historyAfterFirst : AdamState 2 :=
  adamL2Step historyConfig 1 (initialAdamState historyInitial) historyInput

/-- The next coupled step, with the zero supplied vector. -/
def historyAfterSecond : AdamState 2 :=
  adamL2Step historyConfig 1 historyAfterFirst (fun _ => 0)

theorem historyAfterFirst_values :
    historyAfterFirst.step = 1 ∧
      historyAfterFirst.param 0 = 1 ∧ historyAfterFirst.param 1 = 1 ∧
      historyAfterFirst.firstMoment 0 = 5 / 2 ∧ historyAfterFirst.firstMoment 1 = 1 / 2 ∧
      historyAfterFirst.secondMoment 0 = 25 / 2 ∧
      historyAfterFirst.secondMoment 1 = 1 / 2 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    norm_num [historyAfterFirst, historyConfig, historyInitial, historyInput, adamL2Step,
      adamStep, adamDirection, biasCorrect, initialAdamState, firstMomentUpdate,
      secondMomentUpdate]

theorem historyAfterSecond_values :
    historyAfterSecond.param 0 = 5 / 12 ∧ historyAfterSecond.param 1 = 1 / 2 ∧
      historyAfterSecond.secondMoment 0 = 27 / 4 ∧
      historyAfterSecond.secondMoment 1 = 3 / 4 := by
  obtain ⟨hs, hp0, hp1, hm0, hm1, hv0, hv1⟩ := historyAfterFirst_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hm2 : historyAfterSecond.firstMoment 0 = 7 / 4 := by
      show historyConfig.beta1 * historyAfterFirst.firstMoment 0 +
        (1 - historyConfig.beta1) *
          (0 + historyConfig.regularization * historyAfterFirst.param 0) = 7 / 4
      rw [hm0, hp0]
      norm_num [historyConfig]
    have hv2 : historyAfterSecond.secondMoment 0 = 27 / 4 := by
      show historyConfig.beta2 * historyAfterFirst.secondMoment 0 +
        (1 - historyConfig.beta2) *
          (0 + historyConfig.regularization * historyAfterFirst.param 0) ^ 2 = 27 / 4
      rw [hv0, hp0]
      norm_num [historyConfig]
    have hsq : Real.sqrt (27 / 4 / (1 - historyConfig.beta2 ^ (1 + 1))) = 3 := by
      apply (Real.sqrt_eq_iff_eq_sq (by norm_num [historyConfig]) (by norm_num)).2
      norm_num [historyConfig]
    show historyAfterFirst.param 0 - 1 * (historyConfig.learningRate *
        (historyAfterSecond.firstMoment 0 /
          (1 - historyConfig.beta1 ^ (historyAfterFirst.step + 1))) /
        (Real.sqrt (historyAfterSecond.secondMoment 0 /
          (1 - historyConfig.beta2 ^ (historyAfterFirst.step + 1))) + historyConfig.epsilon) +
        0) = 5 / 12
    rw [hs, hp0, hm2, hv2, hsq]
    norm_num [historyConfig]
  all_goals
    norm_num [historyAfterSecond, historyConfig, adamL2Step, adamStep, adamDirection,
      biasCorrect, initialAdamState, firstMomentUpdate, secondMomentUpdate,
      hs, hp0, hp1, hm0, hm1, hv0, hv1]

/-- Equal current parameters and the zero current supplied vector: the coordinate with the
larger stored second moment (and larger past supplied vector) is decreased by the larger
relative amount, `7/12` against `1/2`. -/
theorem history_larger_second_moment_decreases_more :
    historyAfterFirst.param 0 = historyAfterFirst.param 1 ∧
      historyAfterFirst.secondMoment 1 < historyAfterFirst.secondMoment 0 ∧
      (historyAfterFirst.param 1 - historyAfterSecond.param 1) / historyAfterFirst.param 1 <
        (historyAfterFirst.param 0 - historyAfterSecond.param 0) /
          historyAfterFirst.param 0 := by
  obtain ⟨_, hp0, hp1, _, _, hv0, hv1⟩ := historyAfterFirst_values
  obtain ⟨hq0, hq1, _, _⟩ := historyAfterSecond_values
  rw [hp0, hp1, hv0, hv1, hq0, hq1]
  norm_num

/-- Contribution of the current L2 term `λ θ i` to the second-step decrease. -/
def currentL2Share (i : Fin 2) : ℝ :=
  1 * (historyConfig.learningRate *
      ((1 - historyConfig.beta1) * (historyConfig.regularization * historyAfterFirst.param i) /
        (1 - historyConfig.beta1 ^ 2)) /
      (Real.sqrt (biasCorrect historyConfig.beta2 2 historyAfterSecond.secondMoment i) +
        historyConfig.epsilon))

/-- Contribution of the stored first moment to the same decrease. -/
def storedMomentShare (i : Fin 2) : ℝ :=
  1 * (historyConfig.learningRate *
      (historyConfig.beta1 * historyAfterFirst.firstMoment i / (1 - historyConfig.beta1 ^ 2)) /
      (Real.sqrt (biasCorrect historyConfig.beta2 2 historyAfterSecond.secondMoment i) +
        historyConfig.epsilon))

theorem history_share_values :
    currentL2Share 0 = 1 / 6 ∧ currentL2Share 1 = 1 / 3 ∧
      storedMomentShare 0 = 5 / 12 ∧ storedMomentShare 1 = 1 / 6 := by
  obtain ⟨_, hp0, hp1, hm0, hm1, _, _⟩ := historyAfterFirst_values
  obtain ⟨_, _, hv0, hv1⟩ := historyAfterSecond_values
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    norm_num [currentL2Share, storedMomentShare, historyConfig, biasCorrect,
      hp0, hp1, hm0, hm1, hv0, hv1]

/-- The two shares add up to the actual decreases. The current L2 share is ordered as in
lines 379-380 (smaller for the larger stored second moment); the stored first-moment
share is ordered oppositely and reverses the total. -/
theorem history_share_decomposition :
    currentL2Share 0 < currentL2Share 1 ∧ storedMomentShare 1 < storedMomentShare 0 ∧
      historyAfterFirst.param 0 - historyAfterSecond.param 0 =
        currentL2Share 0 + storedMomentShare 0 ∧
      historyAfterFirst.param 1 - historyAfterSecond.param 1 =
        currentL2Share 1 + storedMomentShare 1 := by
  obtain ⟨hl0, hl1, hs0, hs1⟩ := history_share_values
  obtain ⟨_, hp0, hp1, _, _, _, _⟩ := historyAfterFirst_values
  obtain ⟨hq0, hq1, _, _⟩ := historyAfterSecond_values
  rw [hl0, hl1, hs0, hs1, hp0, hp1, hq0, hq1]
  norm_num

end AdamW.ShrinkageMonotonicity.Checks
