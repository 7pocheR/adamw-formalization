import AdamW.ShrinkageHistory
import AdamW.ShrinkageMonotonicityChecks

/-!
Exact instances for `AdamW.ShrinkageHistory`, computed from the existing coupled recurrence
with rational inputs.

- One first step with a supplied vector: the zero-input coefficient, the current L2 share,
  the share of the supplied vector and the difference from the step without regularization
  are `1/2`, `1/3`, `1/3` and `1/6` (`d2_values`).
- The two-step computation `historyAfterFirst`, `historyAfterSecond` of
  `ShrinkageMonotonicityChecks` as a run of `paperRun`: its second decrease is split into the
  shares of the stored supplied vector, the stored L2 term and the current L2 term, and the
  run theorems for the current L2 coefficient apply to it.
- A run with `β₁ = 0` in which one coordinate has the larger parameter and current magnitudes
  and supplied-vector magnitudes at least as large and still the larger current L2 coefficient,
  while both coefficients are below the same-`λ` decoupled coefficient.
- First steps at Algorithm 2's printed `α`, `β₁`, `β₂`, `ε` with `λ = 1/1000`, where the
  larger coefficient comes with growth of the magnitude.
- A run with every supplied vector zero whose second step increases the magnitude.
- A run whose parameter reaches zero and still moves.

Each refuted statement is a proposition defined here. These propositions are not stated in the
paper and are not attributed to it.
-/

noncomputable section

namespace AdamW.ShrinkageHistory.Checks

open AdamSourcePaper
open ShrinkageMonotonicity (firstStepL2Coeff adamL2_first_step_zero_input_coeff
  adamL2_first_step_zero_input_moments adamL2_first_step_relative_decrease)
open ShrinkageMonotonicity.Checks (unitConfig paperDefaultConfig historyConfig historyInitial
  historyInput historyAfterFirst historyAfterSecond historyAfterFirst_values
  historyAfterSecond_values supplied_vector_not_additive)

/-! ## Square roots and short weighted sums -/

private theorem sqrt_four : Real.sqrt 4 = 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_nine : Real.sqrt 9 = 3 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_100_49 : Real.sqrt (100 / 49) = 10 / 7 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_121_49 : Real.sqrt (121 / 49) = 11 / 7 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_one_16 : Real.sqrt (1 / 16) = 1 / 4 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

private theorem sqrt_one_4 : Real.sqrt (1 / 4) = 1 / 2 := by
  apply (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2
  norm_num

theorem expWeightedSum_one (β : ℝ) (a : ℕ → ℝ) : expWeightedSum β a 1 = (1 - β) * a 0 := by
  have h : expWeightedSum β a 1 = β * expWeightedSum β a 0 + (1 - β) * a 0 :=
    expWeightedSum_succ β a 0
  rw [h, expWeightedSum_zero]
  ring

theorem expWeightedSum_two (β : ℝ) (a : ℕ → ℝ) :
    expWeightedSum β a 2 = (1 - β) * β * a 0 + (1 - β) * a 1 := by
  have h : expWeightedSum β a 2 = β * expWeightedSum β a 1 + (1 - β) * a 1 :=
    expWeightedSum_succ β a 1
  rw [h, expWeightedSum_one]
  ring

/-! ## Dropped hypotheses -/

/-- With `β = 2 > 1` the weight `1 - β` is negative and pointwise ordered inputs `0 ≤ 1` give
reversed weighted sums, so `expWeightedSum_le` needs `β ≤ 1`. -/
theorem expWeightedSum_large_beta_reverses :
    expWeightedSum 2 (fun _ => 1) 1 < expWeightedSum 2 (fun _ => 0) 1 := by
  rw [expWeightedSum_one, expWeightedSum_one]
  norm_num

/-- With `λ = 0` the current L2 coefficient is `0` at the corrected second moments `1` and
`4`, so strict antitonicity needs a positive numerator. -/
theorem currentL2Coeff_zero_regularization :
    currentL2Coeff ⟨1, 1 / 2, 1 / 2, 1, 0⟩ 1 0 1 = 0 ∧
      currentL2Coeff ⟨1, 1 / 2, 1 / 2, 1, 0⟩ 1 0 4 = 0 := by
  constructor <;> simp [currentL2Coeff, currentL2Numerator]

/-- With `ε = -1` the coefficient increases from the corrected second moment `0` to `4`
(`-1` to `1`), so antitonicity needs `ε > 0`. -/
theorem currentL2Coeff_negative_epsilon :
    currentL2Coeff ⟨1, 0, 1 / 2, -1, 1⟩ 1 0 0 = -1 ∧
      currentL2Coeff ⟨1, 0, 1 / 2, -1, 1⟩ 1 0 4 = 1 := by
  constructor
  · unfold currentL2Coeff currentL2Numerator
    rw [Real.sqrt_zero]
    norm_num
  · unfold currentL2Coeff currentL2Numerator
    rw [sqrt_four]
    norm_num

/-- With `λ = 0` the left side of `decoupled_div_currentL2Coeff` is `0` while the right side
is `1`, so the ratio identity needs `η λ ≠ 0`. -/
theorem decoupled_ratio_zero_regularization :
    (1 : ℝ) * (⟨1, 0, 1 / 2, 1, 0⟩ : AdamConfig).regularization /
        currentL2Coeff ⟨1, 0, 1 / 2, 1, 0⟩ 1 0 0 = 0 ∧
      (Real.sqrt 0 + (⟨1, 0, 1 / 2, 1, 0⟩ : AdamConfig).epsilon) /
        decoupledThreshold ⟨1, 0, 1 / 2, 1, 0⟩ 0 = 1 := by
  constructor
  · simp
  · rw [Real.sqrt_zero]
    norm_num [decoupledThreshold]

/-! ## One step with a supplied vector: different quantities, exact decomposition -/

/-- Parameter `1` at the initial state, in dimension one. -/
def d2State : AdamState 1 := initialAdamState (fun _ => 1)

/-- Supplied vector `1`. -/
def d2Input : Vec 1 := fun _ => 1

/-- The parameters after the coupled step with `λ = 1` and with `λ = 0`, from
`supplied_vector_not_additive`. -/
theorem d2_params :
    (adamL2Step unitConfig 1 d2State d2Input).param 0 = 1 / 3 ∧
      (adamL2Step {unitConfig with regularization := 0} 1 d2State d2Input).param 0 = 1 / 2 :=
  ⟨supplied_vector_not_additive.1, supplied_vector_not_additive.2.2⟩

theorem d2_corrected : correctedSecondMoment unitConfig 1 d2State d2Input 0 = 4 := by
  rw [correctedSecondMoment_eq]
  norm_num [unitConfig, d2State, d2Input, initialAdamState]

/-- The exact decomposition of this step: the decrease is the share of the supplied vector
plus the current L2 share, over the same denominator. -/
theorem d2_decomposition :
    d2State.param 0 - (adamL2Step unitConfig 1 d2State d2Input).param 0 =
      momentShare unitConfig 1 d2State.step (correctedSecondMoment unitConfig 1 d2State d2Input 0)
          (unitConfig.beta1 * d2State.firstMoment 0 + (1 - unitConfig.beta1) * d2Input 0) +
        currentL2Coeff unitConfig 1 d2State.step
          (correctedSecondMoment unitConfig 1 d2State d2Input 0) * d2State.param 0 := by
  rw [adamL2Step_param_decomposition]
  ring

/-- Five numbers for the same step: the zero-input first-step coefficient `1/2`, the current
L2 share `1/3`, the share of the supplied vector `1/3`, the actual decrease `2/3`, and the
difference `1/6` between the steps with `λ = 0` and with `λ = 1`. -/
theorem d2_values :
    firstStepL2Coeff unitConfig 1 (d2State.param 0) = 1 / 2 ∧
      currentL2Coeff unitConfig 1 d2State.step
          (correctedSecondMoment unitConfig 1 d2State d2Input 0) * d2State.param 0 = 1 / 3 ∧
      momentShare unitConfig 1 d2State.step (correctedSecondMoment unitConfig 1 d2State d2Input 0)
          (unitConfig.beta1 * d2State.firstMoment 0 + (1 - unitConfig.beta1) * d2Input 0) =
        1 / 3 ∧
      d2State.param 0 - (adamL2Step unitConfig 1 d2State d2Input).param 0 = 2 / 3 ∧
      (adamL2Step {unitConfig with regularization := 0} 1 d2State d2Input).param 0 -
          (adamL2Step unitConfig 1 d2State d2Input).param 0 = 1 / 6 := by
  obtain ⟨h1, h2⟩ := d2_params
  have hd : d2State.param 0 = 1 := rfl
  have hs : d2State.step = 0 := rfl
  have hm : d2State.firstMoment 0 = 0 := rfl
  have hg : d2Input 0 = 1 := rfl
  rw [d2_corrected, hd, hs, hm, hg, h1, h2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [firstStepL2Coeff, unitConfig]
  · unfold currentL2Coeff currentL2Numerator
    rw [sqrt_four]
    norm_num [unitConfig]
  · unfold momentShare
    rw [sqrt_four]
    norm_num [unitConfig]
  · norm_num
  · norm_num

/-- The difference `1/6` of `d2_values` is an instance of
`adamL2_first_step_regularization_effect`. -/
theorem d2_regularization_effect :
    (adamL2Step {unitConfig with regularization := 0} 1 d2State d2Input).param 0 -
        (adamL2Step unitConfig 1 d2State d2Input).param 0 =
      1 * unitConfig.learningRate * unitConfig.epsilon * (unitConfig.regularization * 1) /
        ((|d2Input 0| + unitConfig.epsilon) *
          (|d2Input 0| + |unitConfig.regularization * 1| + unitConfig.epsilon)) ∧
      1 * unitConfig.learningRate * unitConfig.epsilon * (unitConfig.regularization * 1) /
        ((|d2Input 0| + unitConfig.epsilon) *
          (|d2Input 0| + |unitConfig.regularization * 1| + unitConfig.epsilon)) = 1 / 6 := by
  constructor
  · exact adamL2_first_step_regularization_effect unitConfig 1 (fun _ => 1) d2Input
      (by norm_num [unitConfig]) (by norm_num [unitConfig]) (by norm_num [unitConfig]) 0
      (by norm_num [unitConfig, d2Input])
  · norm_num [unitConfig, d2Input]

/-! ## The history computation as a run, and the split of its second decrease -/

/-- The supplied vectors of `historyAfterFirst` and `historyAfterSecond` as a time-indexed
input: `historyInput`, then the zero vector. -/
def historyRunInput : ℕ → AdamState 2 → Vec 2
  | 0, _ => historyInput
  | _ + 1, _ => fun _ => 0

theorem historyRun_one :
    paperRun (fun _ => historyConfig) (fun _ => 1) false historyRunInput
      (initialAdamState historyInitial) 1 = historyAfterFirst := rfl

theorem historyRun_two :
    paperRun (fun _ => historyConfig) (fun _ => 1) false historyRunInput
      (initialAdamState historyInitial) 2 = historyAfterSecond := rfl

/-- The corrected second moments `9` and `1` of the second update. -/
theorem history_corrected :
    runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0 = 9 ∧
      runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1 = 1 := by
  obtain ⟨hs, hp0, hp1, _, _, hv0, hv1⟩ := historyAfterFirst_values
  constructor
  · show correctedSecondMoment historyConfig 1 historyAfterFirst (fun _ => 0) 0 = 9
    rw [correctedSecondMoment_eq, hs, hp0, hv0]
    norm_num [historyConfig]
  · show correctedSecondMoment historyConfig 1 historyAfterFirst (fun _ => 0) 1 = 1
    rw [correctedSecondMoment_eq, hs, hp1, hv1]
    norm_num [historyConfig]

/-- The current L2 coefficients `1/6` and `1/3` of the second update. -/
theorem history_coefficients :
    runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0 = 1 / 6 ∧
      runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1 = 1 / 3 := by
  obtain ⟨hw0, hw1⟩ := history_corrected
  obtain ⟨hs, -⟩ := historyAfterFirst_values
  constructor
  · show currentL2Coeff historyConfig 1 historyAfterFirst.step
        (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) 1 0) = 1 / 6
    rw [hw0, hs]
    unfold currentL2Coeff currentL2Numerator
    rw [sqrt_nine]
    norm_num [historyConfig]
  · show currentL2Coeff historyConfig 1 historyAfterFirst.step
        (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) 1 1) = 1 / 3
    rw [hw1, hs]
    unfold currentL2Coeff currentL2Numerator
    rw [Real.sqrt_one]
    norm_num [historyConfig]

/-- The split of `run_decrease_split` for the second update of the history computation. -/
theorem history_split (i : Fin 2) :
    historyAfterFirst.param i - historyAfterSecond.param i =
      runInitialShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 i +
        runSuppliedShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 i +
        runPastL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 i +
        runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) 1 i * historyAfterFirst.param i :=
  run_decrease_split (fun _ => historyConfig) (fun _ => 1) historyRunInput
    (initialAdamState historyInitial) (1 / 2) 1 (fun _ _ => rfl) i

/-- Values of the shares: the initial first moment contributes `0`, the stored supplied
vector `19/72` and `-1/12`, the stored L2 term `11/72` and `1/4`. -/
theorem history_share_values :
    runInitialShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 0 = 0 ∧
      runSuppliedShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 0 = 19 / 72 ∧
      runPastL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 0 = 11 / 72 ∧
      runInitialShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 1 = 0 ∧
      runSuppliedShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 1 = -(1 / 12) ∧
      runPastL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 1 = 1 / 4 := by
  obtain ⟨hw0, hw1⟩ := history_corrected
  obtain ⟨hs, -⟩ := historyAfterFirst_values
  have hsup : ∀ i : Fin 2,
      expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => historyConfig) (fun _ => 1)
        historyRunInput (initialAdamState historyInitial) k i) (1 + 1) =
        1 / 4 * historyInput i := by
    intro i
    show expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => historyConfig) (fun _ => 1)
      historyRunInput (initialAdamState historyInitial) k i) 2 = 1 / 4 * historyInput i
    rw [expWeightedSum_two]
    show (1 - 1 / 2) * (1 / 2) * historyInput i + (1 - 1 / 2) * 0 = 1 / 4 * historyInput i
    ring
  have hl2 : ∀ i : Fin 2,
      1 / 2 * expWeightedSum (1 / 2) (fun k => runL2Term (fun _ => historyConfig)
        (fun _ => 1) historyRunInput (initialAdamState historyInitial) k i) 1 =
        1 / 4 * historyInitial i := by
    intro i
    rw [expWeightedSum_one]
    show 1 / 2 * ((1 - 1 / 2) * (historyConfig.regularization * historyInitial i)) =
      1 / 4 * historyInitial i
    rw [show historyConfig.regularization = 1 from rfl]
    ring
  have hfm : ∀ i : Fin 2, (initialAdamState historyInitial).firstMoment i = 0 := fun _ => rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold runInitialShare
    rw [hfm, mul_zero, momentShare_zero]
  · show momentShare historyConfig 1 historyAfterFirst.step
      (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0)
      (expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => historyConfig) (fun _ => 1)
        historyRunInput (initialAdamState historyInitial) k 0) (1 + 1)) = 19 / 72
    rw [hw0, hs, hsup]
    unfold momentShare
    rw [sqrt_nine]
    norm_num [historyConfig, historyInput]
  · show momentShare historyConfig 1 historyAfterFirst.step
      (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0)
      (1 / 2 * expWeightedSum (1 / 2) (fun k => runL2Term (fun _ => historyConfig)
        (fun _ => 1) historyRunInput (initialAdamState historyInitial) k 0) 1) = 11 / 72
    rw [hw0, hs, hl2]
    unfold momentShare
    rw [sqrt_nine]
    norm_num [historyConfig, historyInitial]
  · unfold runInitialShare
    rw [hfm, mul_zero, momentShare_zero]
  · show momentShare historyConfig 1 historyAfterFirst.step
      (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1)
      (expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => historyConfig) (fun _ => 1)
        historyRunInput (initialAdamState historyInitial) k 1) (1 + 1)) = -(1 / 12)
    rw [hw1, hs, hsup]
    unfold momentShare
    rw [Real.sqrt_one]
    norm_num [historyConfig, historyInput]
  · show momentShare historyConfig 1 historyAfterFirst.step
      (runCorrectedSecondMoment (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1)
      (1 / 2 * expWeightedSum (1 / 2) (fun k => runL2Term (fun _ => historyConfig)
        (fun _ => 1) historyRunInput (initialAdamState historyInitial) k 1) 1) = 1 / 4
    rw [hw1, hs, hl2]
    unfold momentShare
    rw [Real.sqrt_one]
    norm_num [historyConfig, historyInitial]

/-- The shares of all L2 terms, stored and current: `23/72` and `7/12`, that is `42/72`. -/
theorem history_total_l2_shares :
    runTotalL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 0 = 23 / 72 ∧
      runTotalL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) (1 / 2) 1 1 = 7 / 12 := by
  obtain ⟨-, -, c0, -, -, c1⟩ := history_share_values
  obtain ⟨k0, k1⟩ := history_coefficients
  obtain ⟨_, hp0, hp1, -⟩ := historyAfterFirst_values
  constructor
  · rw [runTotalL2Share_eq (fun _ => historyConfig) (fun _ => 1) historyRunInput
      (initialAdamState historyInitial) (1 / 2) 1 rfl 0, c0, k0, historyRun_one, hp0]
    norm_num
  · rw [runTotalL2Share_eq (fun _ => historyConfig) (fun _ => 1) historyRunInput
      (initialAdamState historyInitial) (1 / 2) 1 rfl 1, c1, k1, historyRun_one, hp1]
    norm_num

/-- The shares of all L2 terms are smaller for the coordinate with the larger stored second
moment. The stored supplied-vector shares, `19/72` against `-6/72`, are ordered oppositely
and reverse the total decreases `7/12` and `1/2`. -/
theorem history_split_orders :
    historyAfterFirst.secondMoment 1 < historyAfterFirst.secondMoment 0 ∧
      runTotalL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 0 <
        runTotalL2Share (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 1 ∧
      runSuppliedShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 1 <
        runSuppliedShare (fun _ => historyConfig) (fun _ => 1) historyRunInput
          (initialAdamState historyInitial) (1 / 2) 1 0 ∧
      historyAfterFirst.param 1 - historyAfterSecond.param 1 <
        historyAfterFirst.param 0 - historyAfterSecond.param 0 := by
  obtain ⟨a0, b0, c0, a1, b1, c1⟩ := history_share_values
  obtain ⟨t0, t1⟩ := history_total_l2_shares
  obtain ⟨k0, k1⟩ := history_coefficients
  obtain ⟨_, hp0, hp1, _, _, hv0, hv1⟩ := historyAfterFirst_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hv0, hv1]
    norm_num
  · rw [t0, t1]
    norm_num
  · rw [b0, b1]
    norm_num
  · rw [history_split 0, history_split 1, a0, b0, c0, a1, b1, c1, k0, k1, hp0, hp1]
    norm_num

/-- The summed vectors `g + λ θ` of the two updates: `(5, 1)`, then `(1, 1)`. -/
theorem history_summed :
    runSummed (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 0 0 = 5 ∧
      runSummed (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 0 1 = 1 ∧
      runSummed (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0 = 1 ∧
      runSummed (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1 = 1 := by
  obtain ⟨_, hp0, hp1, -⟩ := historyAfterFirst_values
  refine ⟨?_, ?_, ?_, ?_⟩
  · show historyInput 0 + historyConfig.regularization * historyInitial 0 = 5
    norm_num [historyInput, historyConfig, historyInitial]
  · show historyInput 1 + historyConfig.regularization * historyInitial 1 = 1
    norm_num [historyInput, historyConfig, historyInitial]
  · show 0 + historyConfig.regularization * historyAfterFirst.param 0 = 1
    rw [hp0]
    norm_num [historyConfig]
  · show 0 + historyConfig.regularization * historyAfterFirst.param 1 = 1
    rw [hp1]
    norm_num [historyConfig]

/-- `run_currentL2Coeff_anti` applies to the history run: coordinate `0` has summed
magnitudes `(5, 1)` against `(1, 1)` and the smaller current L2 coefficient at the second
update, while its total decrease is the larger one (`history_split_orders`). -/
theorem history_coefficient_order :
    runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 0 ≤
      runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 1 1 := by
  obtain ⟨s00, s01, s10, s11⟩ := history_summed
  apply run_currentL2Coeff_anti (fun _ => historyConfig) (fun _ => 1) historyRunInput
    (initialAdamState historyInitial) (1 / 2) 1 1 0 (by norm_num) (by norm_num)
    (fun _ _ => rfl)
  · exact currentL2Numerator_nonneg _ _ _ (by norm_num) (by norm_num [historyConfig])
      (by norm_num [historyConfig]) (by norm_num [historyConfig])
      (by norm_num [historyConfig])
  · norm_num [historyConfig]
  · exact le_refl _
  · intro k hk
    interval_cases k
    · norm_num [s01, s00]
    · norm_num [s11, s10]

/-- `run_currentL2Coeff_strictAnti` applies at the first update, where the summed magnitudes
are strictly ordered. -/
theorem history_first_coefficient_order :
    runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 0 0 <
      runCurrentL2Coeff (fun _ => historyConfig) (fun _ => 1) historyRunInput
        (initialAdamState historyInitial) 0 1 := by
  obtain ⟨s00, s01, -, -⟩ := history_summed
  apply run_currentL2Coeff_strictAnti (fun _ => historyConfig) (fun _ => 1) historyRunInput
    (initialAdamState historyInitial) (1 / 2) 0 1 0 (by norm_num) (by norm_num)
    (fun _ _ => rfl)
  · exact currentL2Numerator_pos _ _ _ (by norm_num) (by norm_num [historyConfig])
      (by norm_num [historyConfig]) (by norm_num [historyConfig])
      (by norm_num [historyConfig])
  · norm_num [historyConfig]
  · exact le_refl _
  · exact le_refl _
  · intro k hk
    omega
  · rw [s01, s00]
    norm_num

/-! ## A run with `β₁ = 0`: an ordering by separate amplitudes fails -/

/-- `α = 1`, `β₁ = 0`, `β₂ = 24/25`, `ε = 2`, `λ = 1`. -/
def e1Config : AdamConfig := ⟨1, 0, 24 / 25, 2, 1⟩

def e1Initial : Vec 2 := ![2, 3 / 2]

/-- Supplied vector `(-2, 1/2)` at the first update, then the zero vector. -/
def e1Input : ℕ → AdamState 2 → Vec 2
  | 0, _ => ![-2, 1 / 2]
  | _ + 1, _ => fun _ => 0

theorem e1Run_zero :
    paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 0 =
      initialAdamState e1Initial := rfl

theorem e1Run_one :
    paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1 =
      adamL2Step e1Config 1 (initialAdamState e1Initial) ![-2, 1 / 2] := rfl

theorem e1Run_two :
    paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 2 =
      adamL2Step e1Config 1
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1)
        (fun _ => 0) := rfl

/-- The state after the first update: parameters `(2, 1)`, first moments `(0, 2)`, second
moments `(0, 4/25)`. -/
theorem e1_state_one :
    (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).step = 1 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 0 = 2 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 1 = 1 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).firstMoment 0 = 0 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).firstMoment 1 = 2 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).secondMoment 0 = 0 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).secondMoment 1 = 4 / 25 := by
  have hw0 : correctedSecondMoment e1Config 1 (initialAdamState e1Initial) ![-2, 1 / 2] 0 =
      0 := by
    rw [correctedSecondMoment_eq]
    norm_num [e1Config, e1Initial, initialAdamState]
  have hw1 : correctedSecondMoment e1Config 1 (initialAdamState e1Initial) ![-2, 1 / 2] 1 =
      4 := by
    rw [correctedSecondMoment_eq]
    norm_num [e1Config, e1Initial, initialAdamState]
  rw [e1Run_one]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [adamL2Step_param_decomposition, hw0]
    unfold momentShare currentL2Coeff currentL2Numerator
    rw [Real.sqrt_zero]
    norm_num [e1Config, e1Initial, initialAdamState]
  · rw [adamL2Step_param_decomposition, hw1]
    unfold momentShare currentL2Coeff currentL2Numerator
    rw [sqrt_four]
    norm_num [e1Config, e1Initial, initialAdamState]
  · rw [adamL2Step_firstMoment]
    norm_num [e1Config, e1Initial, initialAdamState]
  · rw [adamL2Step_firstMoment]
    norm_num [e1Config, e1Initial, initialAdamState]
  · rw [adamL2Step_secondMoment]
    norm_num [e1Config, e1Initial, initialAdamState]
  · rw [adamL2Step_secondMoment]
    norm_num [e1Config, e1Initial, initialAdamState]

/-- The corrected second moments `100/49` and `121/49` of the second update. -/
theorem e1_corrected :
    runCorrectedSecondMoment (fun _ => e1Config) (fun _ => 1) e1Input
        (initialAdamState e1Initial) 1 0 = 100 / 49 ∧
      runCorrectedSecondMoment (fun _ => e1Config) (fun _ => 1) e1Input
        (initialAdamState e1Initial) 1 1 = 121 / 49 := by
  obtain ⟨hs, hp0, hp1, _, _, hv0, hv1⟩ := e1_state_one
  constructor
  · show correctedSecondMoment e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1)
      (fun _ => 0) 0 = 100 / 49
    rw [correctedSecondMoment_eq, hs, hp0, hv0]
    norm_num [e1Config]
  · show correctedSecondMoment e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1)
      (fun _ => 0) 1 = 121 / 49
    rw [correctedSecondMoment_eq, hs, hp1, hv1]
    norm_num [e1Config]

/-- The current L2 coefficients `7/24` and `7/25` of the second update. -/
theorem e1_coefficients :
    runCurrentL2Coeff (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1
        0 = 7 / 24 ∧
      runCurrentL2Coeff (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1
        1 = 7 / 25 := by
  obtain ⟨w0, w1⟩ := e1_corrected
  obtain ⟨hs, -⟩ := e1_state_one
  constructor
  · show currentL2Coeff e1Config 1
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).step
        (runCorrectedSecondMoment (fun _ => e1Config) (fun _ => 1) e1Input
          (initialAdamState e1Initial) 1 0) = 7 / 24
    rw [w0, hs]
    unfold currentL2Coeff currentL2Numerator
    rw [sqrt_100_49]
    norm_num [e1Config]
  · show currentL2Coeff e1Config 1
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).step
        (runCorrectedSecondMoment (fun _ => e1Config) (fun _ => 1) e1Input
          (initialAdamState e1Initial) 1 1) = 7 / 25
    rw [w1, hs]
    unfold currentL2Coeff currentL2Numerator
    rw [sqrt_121_49]
    norm_num [e1Config]

/-- With `β₁ = 0` and the zero supplied vector, the second update multiplies each parameter by
`1 - κ`: the parameters become `17/12` and `18/25`. -/
theorem e1_state_two :
    (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 2).param 0 = 17 / 12 ∧
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 2).param 1 = 18 / 25 := by
  obtain ⟨c0, c1⟩ := e1_coefficients
  obtain ⟨_, hp0, hp1, -⟩ := e1_state_one
  have k0 : currentL2Coeff e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
        (initialAdamState e1Initial) 1).step
      (correctedSecondMoment e1Config 1
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1) (fun _ => 0) 0) = 7 / 24 := c0
  have k1 : currentL2Coeff e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
        (initialAdamState e1Initial) 1).step
      (correctedSecondMoment e1Config 1
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1) (fun _ => 0) 1) = 7 / 25 := c1
  rw [e1Run_two]
  constructor
  · rw [adamL2Step_param_of_bracket_zero e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1)
      (fun _ => 0) 0 (by norm_num [e1Config]), k0, hp0]
    norm_num
  · rw [adamL2Step_param_of_bracket_zero e1Config 1
      (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input (initialAdamState e1Initial) 1)
      (fun _ => 0) 1 (by norm_num [e1Config]), k1, hp1]
    norm_num

/-- The signed relative decreases of the second update equal the coefficients, `7/24` and
`7/25`. -/
theorem e1_relative_decreases :
    ((paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
            (initialAdamState e1Initial) 1).param 0 -
          (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
            (initialAdamState e1Initial) 2).param 0) /
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 0 = 7 / 24 ∧
      ((paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
            (initialAdamState e1Initial) 1).param 1 -
          (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
            (initialAdamState e1Initial) 2).param 1) /
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 1 = 7 / 25 := by
  obtain ⟨_, hp0, hp1, -⟩ := e1_state_one
  obtain ⟨q0, q1⟩ := e1_state_two
  rw [hp0, hp1, q0, q1]
  norm_num

/-- The summed vectors `g + λ θ` of the two updates are `(0, 2)` and `(2, 1)`: their
magnitudes are not ordered in the same direction at both updates. -/
theorem e1_summed :
    runSummed (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 0 0 = 0 ∧
      runSummed (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 0 1 = 2 ∧
      runSummed (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1 0 = 2 ∧
      runSummed (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1 1 =
        1 := by
  obtain ⟨_, hp0, hp1, -⟩ := e1_state_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (![-2, 1 / 2] : Vec 2) 0 + e1Config.regularization * e1Initial 0 = 0
    norm_num [e1Config, e1Initial]
  · show (![-2, 1 / 2] : Vec 2) 1 + e1Config.regularization * e1Initial 1 = 2
    norm_num [e1Config, e1Initial]
  · show 0 + e1Config.regularization *
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 0 = 2
    rw [hp0]
    norm_num [e1Config]
  · show 0 + e1Config.regularization *
        (paperRun (fun _ => e1Config) (fun _ => 1) false e1Input
          (initialAdamState e1Initial) 1).param 1 = 1
    rw [hp1]
    norm_num [e1Config]

/-- Both current L2 coefficients of the second update are below the same-`λ` decoupled
coefficient `η λ = 1`: the run agrees with the comparison with weight decay at both
coordinates. The threshold of the comparison is `1`. -/
theorem e1_below_decoupled :
    decoupledThreshold e1Config 1 = 1 ∧
      runCurrentL2Coeff (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1
        0 < 1 * e1Config.regularization ∧
      runCurrentL2Coeff (fun _ => e1Config) (fun _ => 1) e1Input (initialAdamState e1Initial) 1
        1 < 1 * e1Config.regularization := by
  obtain ⟨c0, c1⟩ := e1_coefficients
  refine ⟨?_, ?_, ?_⟩
  · norm_num [decoupledThreshold, e1Config]
  · rw [c0]
    norm_num [e1Config]
  · rw [c1]
    norm_num [e1Config]

/-- This proposition is not stated in the paper: it has the form of line 379's ordering between
weights, with the separate parameter and supplied-vector amplitudes named in line 164 in place
of the summed magnitude. Within one coupled run, if coordinate `i` has parameter and
supplied-vector magnitudes at least those of coordinate `j` at every state up to `N`, then its
current L2 coefficient at the update from state `N` is at most that of `j`. -/
def SeparateAmplitudeOrdering : Prop :=
  ∀ (n : ℕ) (p : ℕ → AdamConfig) (η : ℕ → ℝ) (input : ℕ → AdamState n → Vec n) (θ : Vec n)
    (N : ℕ) (i j : Fin n),
    (∀ k, OrdinaryDomain (p k) 0) → (∀ k, 0 < η k) → (∀ k, 0 < (p k).learningRate) →
    (∀ k, 0 < (p k).regularization) →
    (∀ k, k ≤ N → |(paperRun p η false input (initialAdamState θ) k).param j| ≤
      |(paperRun p η false input (initialAdamState θ) k).param i|) →
    (∀ k, k ≤ N → |runSupplied p η input (initialAdamState θ) k j| ≤
      |runSupplied p η input (initialAdamState θ) k i|) →
    runCurrentL2Coeff p η input (initialAdamState θ) N i ≤
      runCurrentL2Coeff p η input (initialAdamState θ) N j

/-- The run above refutes the ordering: coordinate `0` has parameter magnitudes `2, 2`
against `3/2, 1` and supplied magnitudes `2, 0` against `1/2, 0`, and its current L2
coefficient `7/24` exceeds `7/25`. -/
theorem not_separateAmplitudeOrdering : ¬ SeparateAmplitudeOrdering := by
  intro h
  obtain ⟨c0, c1⟩ := e1_coefficients
  obtain ⟨_, hp0, hp1, -⟩ := e1_state_one
  have h1 := h 2 (fun _ => e1Config) (fun _ => 1) e1Input e1Initial 1 0 1
    (fun _ => by constructor <;> norm_num [e1Config]) (fun _ => by norm_num)
    (fun _ => by norm_num [e1Config]) (fun _ => by norm_num [e1Config])
    (fun k hk => by
      interval_cases k
      · rw [e1Run_zero]
        norm_num [initialAdamState, e1Initial]
      · norm_num [hp0, hp1])
    (fun k hk => by
      interval_cases k
      · show |(![-2, 1 / 2] : Vec 2) 1| ≤ |(![-2, 1 / 2] : Vec 2) 0|
        norm_num
      · show |(0 : ℝ)| ≤ |(0 : ℝ)|
        exact le_refl _)
  rw [c0, c1] at h1
  norm_num at h1

/-! ## First steps at Algorithm 2's printed hyperparameters -/

/-- Initial parameters `1/10000` and `1/1000`. -/
def e2Initial : Vec 2 := ![1 / 10000, 1 / 1000]

theorem e2_coefficients :
    firstStepL2Coeff paperDefaultConfig 1 (1 / 10000) = 100 / 11 ∧
      firstStepL2Coeff paperDefaultConfig 1 (1 / 1000) = 100 / 101 := by
  constructor <;> norm_num [firstStepL2Coeff, paperDefaultConfig]

theorem e2_params :
    (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 0 =
        -(89 / 110000) ∧
      (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 1 =
        1 / 101000 := by
  obtain ⟨h0, h1⟩ := e2_coefficients
  have hβ1 : paperDefaultConfig.beta1 < 1 := by norm_num [paperDefaultConfig]
  have hβ2 : paperDefaultConfig.beta2 < 1 := by norm_num [paperDefaultConfig]
  constructor
  · rw [adamL2_first_step_zero_input_coeff paperDefaultConfig 1 e2Initial hβ1 hβ2 0,
      show e2Initial 0 = 1 / 10000 from rfl, h0]
    norm_num
  · rw [adamL2_first_step_zero_input_coeff paperDefaultConfig 1 e2Initial hβ1 hβ2 1,
      show e2Initial 1 = 1 / 1000 from rfl, h1]
    norm_num

/-- Without regularization the same first steps leave both parameters unchanged. -/
theorem e2_counterfactual :
    (adamL2Step {paperDefaultConfig with regularization := 0} 1 (initialAdamState e2Initial)
        (fun _ => 0)).param 0 = 1 / 10000 ∧
      (adamL2Step {paperDefaultConfig with regularization := 0} 1 (initialAdamState e2Initial)
        (fun _ => 0)).param 1 = 1 / 1000 := by
  rw [AdamInequivalence.adamL2_first_step_zero_input_param
    {paperDefaultConfig with regularization := 0} 1 e2Initial
    (by norm_num [paperDefaultConfig]) (by norm_num [paperDefaultConfig])]
  constructor <;> norm_num [e2Initial]

/-- Three different quantities at each coordinate. At `1/10000`: signed relative decrease
`100/11`, magnitude change `+39/55000`, difference from the unregularized step `1/1100`. At
`1/1000`: `100/101`, `-1/1010` and `1/1010`. The coordinate with the larger relative decrease
grows in magnitude. -/
theorem e2_three_quantities :
    (e2Initial 0 -
          (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 0) /
        e2Initial 0 = 100 / 11 ∧
      |(adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 0| -
          |e2Initial 0| = 39 / 55000 ∧
      (adamL2Step {paperDefaultConfig with regularization := 0} 1 (initialAdamState e2Initial)
            (fun _ => 0)).param 0 -
          (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 0 =
        1 / 1100 ∧
      (e2Initial 1 -
          (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 1) /
        e2Initial 1 = 100 / 101 ∧
      |(adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 1| -
          |e2Initial 1| = -(1 / 1010) ∧
      (adamL2Step {paperDefaultConfig with regularization := 0} 1 (initialAdamState e2Initial)
            (fun _ => 0)).param 1 -
          (adamL2Step paperDefaultConfig 1 (initialAdamState e2Initial) (fun _ => 0)).param 1 =
        1 / 1010 := by
  obtain ⟨p0, p1⟩ := e2_params
  obtain ⟨z0, z1⟩ := e2_counterfactual
  rw [p0, p1, z0, z1, show e2Initial 0 = 1 / 10000 from rfl,
    show e2Initial 1 = 1 / 1000 from rfl]
  norm_num

/-- At these hyperparameters and `η = 1`, the first coupled step from the initial state with
the zero supplied vector increases the magnitude of a nonzero coordinate exactly when that
magnitude is below `49/100000`. -/
theorem paper_defaults_first_step_growth_iff {n : ℕ} (θ : Vec n) (i : Fin n)
    (hθ : θ i ≠ 0) :
    |θ i| < |(adamL2Step paperDefaultConfig 1 (initialAdamState θ) (fun _ => 0)).param i| ↔
      |θ i| < 49 / 100000 := by
  have hβ1 : paperDefaultConfig.beta1 < 1 := by norm_num [paperDefaultConfig]
  have hβ2 : paperDefaultConfig.beta2 < 1 := by norm_num [paperDefaultConfig]
  have hpos : 0 < |θ i| := abs_pos.mpr hθ
  have hD : 0 < 1 / 1000 * |θ i| + 1 / 100000000 := by positivity
  have hk : firstStepL2Coeff paperDefaultConfig 1 (θ i) =
      1 / 1000000 / (1 / 1000 * |θ i| + 1 / 100000000) := by
    unfold firstStepL2Coeff
    rw [show paperDefaultConfig.learningRate = 1 / 1000 from rfl,
      show paperDefaultConfig.regularization = 1 / 1000 from rfl,
      show paperDefaultConfig.epsilon = 1 / 100000000 from rfl, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 1000)]
    norm_num
  have hkpos : 0 < 1 / 1000000 / (1 / 1000 * |θ i| + 1 / 100000000) :=
    div_pos (by norm_num) hD
  rw [adamL2_first_step_zero_input_coeff paperDefaultConfig 1 θ hβ1 hβ2 i, abs_mul, hk,
    lt_mul_iff_one_lt_left hpos, lt_abs]
  constructor
  · rintro (h | h)
    · linarith
    · have h2 : 2 < 1 / 1000000 / (1 / 1000 * |θ i| + 1 / 100000000) := by linarith
      rw [lt_div_iff₀ hD] at h2
      linarith
  · intro h
    right
    have h2 : 2 < 1 / 1000000 / (1 / 1000 * |θ i| + 1 / 100000000) := by
      rw [lt_div_iff₀ hD]
      linarith
    linarith

/-- The statement that the first coupled step from the initial state with the zero supplied
vector never increases the magnitude of a coordinate, for every configuration in the
ordinary domain with positive multiplier, learning rate and regularization. -/
def FirstStepNoGrowth : Prop :=
  ∀ (n : ℕ) (c : AdamConfig) (η : ℝ) (θ : Vec n) (i : Fin n),
    OrdinaryDomain c 0 → 0 < η → 0 < c.learningRate → 0 < c.regularization →
      |(adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i| ≤ |θ i|

theorem not_firstStepNoGrowth : ¬ FirstStepNoGrowth := by
  intro h
  have h1 := h 2 paperDefaultConfig 1 e2Initial 0
    (by constructor <;> norm_num [paperDefaultConfig]) (by norm_num)
    (by norm_num [paperDefaultConfig]) (by norm_num [paperDefaultConfig])
  rw [e2_params.1, show e2Initial 0 = 1 / 10000 from rfl] at h1
  norm_num at h1

/-- The statement that, within one first coupled step, a coordinate with the larger
first-step coefficient ends with a magnitude ratio `|θ'_i| / |θ_i|` at most that of a
coordinate with the smaller coefficient. -/
def CoefficientOrdersMagnitudeRatio : Prop :=
  ∀ (n : ℕ) (c : AdamConfig) (η : ℝ) (θ : Vec n) (i j : Fin n),
    OrdinaryDomain c 0 → 0 < η → 0 < c.learningRate → 0 < c.regularization →
      θ i ≠ 0 → θ j ≠ 0 →
      firstStepL2Coeff c η (θ j) < firstStepL2Coeff c η (θ i) →
      |(adamL2Step c η (initialAdamState θ) (fun _ => 0)).param i| / |θ i| ≤
        |(adamL2Step c η (initialAdamState θ) (fun _ => 0)).param j| / |θ j|

theorem not_coefficientOrdersMagnitudeRatio : ¬ CoefficientOrdersMagnitudeRatio := by
  intro h
  obtain ⟨k0, k1⟩ := e2_coefficients
  have h1 := h 2 paperDefaultConfig 1 e2Initial 0 1
    (by constructor <;> norm_num [paperDefaultConfig]) (by norm_num)
    (by norm_num [paperDefaultConfig]) (by norm_num [paperDefaultConfig])
    (by norm_num [e2Initial]) (by norm_num [e2Initial])
    (by
      rw [show e2Initial 0 = 1 / 10000 from rfl, show e2Initial 1 = 1 / 1000 from rfl, k0, k1]
      norm_num)
  rw [e2_params.1, e2_params.2, show e2Initial 0 = 1 / 10000 from rfl,
    show e2Initial 1 = 1 / 1000 from rfl] at h1
  norm_num at h1

/-! ## A run with every supplied vector zero -/

/-- `α = 1`, `β₁ = 1/2`, `β₂ = 1/4`, `ε = 3/10`, `λ = 1`. -/
def e3Config : AdamConfig := ⟨1, 1 / 2, 1 / 4, 3 / 10, 1⟩

theorem e3Run_one :
    paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 =
      adamL2Step e3Config 1 (initialAdamState (fun _ : Fin 1 => 1 / 2)) (fun _ => 0) := rfl

/-- The first update: parameter `-1/8`, first moment `1/4`, second moment `3/16`. -/
theorem e3_state_one :
    (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).step = 1 ∧
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0 = -(1 / 8) ∧
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).firstMoment 0 = 1 / 4 ∧
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).secondMoment 0 = 3 / 16 := by
  have hβ1 : e3Config.beta1 < 1 := by norm_num [e3Config]
  have hβ2 : e3Config.beta2 < 1 := by norm_num [e3Config]
  obtain ⟨_, hm, hv, -⟩ :=
    adamL2_first_step_zero_input_moments e3Config 1 (fun _ : Fin 1 => 1 / 2) hβ1 hβ2 0
  rw [e3Run_one]
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [adamL2_first_step_zero_input_coeff e3Config 1 (fun _ : Fin 1 => 1 / 2) hβ1 hβ2 0]
    norm_num [firstStepL2Coeff, e3Config]
  · rw [hm]
    norm_num [e3Config]
  · rw [hv]
    norm_num [e3Config]

theorem e3_corrected :
    runCorrectedSecondMoment (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 0 = 1 / 16 := by
  obtain ⟨hs, hp, _, hv⟩ := e3_state_one
  show correctedSecondMoment e3Config 1
    (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1) (fun _ => 0) 0 = 1 / 16
  rw [correctedSecondMoment_eq, hs, hp, hv]
  norm_num [e3Config]

/-- The current L2 coefficient of the second update is positive, `40/33`. -/
theorem e3_coefficient :
    runCurrentL2Coeff (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 0 = 40 / 33 := by
  obtain ⟨hs, -⟩ := e3_state_one
  show currentL2Coeff e3Config 1
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).step
      (runCorrectedSecondMoment (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 0) = 40 / 33
  rw [e3_corrected, hs]
  unfold currentL2Coeff currentL2Numerator
  rw [sqrt_one_16]
  norm_num [e3Config]

/-- The split of the second decrease: no initial or supplied share, a stored L2 share
`10/33`, and a current L2 share `-5/33` (the current parameter is negative). -/
theorem e3_shares :
    runInitialShare (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (1 / 2) 1 0 = 0 ∧
      runSuppliedShare (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (1 / 2) 1 0 = 0 ∧
      runPastL2Share (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (1 / 2) 1 0 = 10 / 33 ∧
      runCurrentL2Coeff (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 0 *
        (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0 = -(5 / 33) := by
  obtain ⟨hs, hp, -⟩ := e3_state_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold runInitialShare
    rw [show (initialAdamState (fun _ : Fin 1 => (1 / 2 : ℝ))).firstMoment 0 = 0 from rfl,
      mul_zero, momentShare_zero]
  · unfold runSuppliedShare
    rw [show expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => e3Config) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => (1 / 2 : ℝ))) k 0) (1 + 1) = 0 by
      show expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => e3Config) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => (1 / 2 : ℝ))) k 0) 2 = 0
      rw [expWeightedSum_two]
      show (1 - 1 / 2) * (1 / 2) * (0 : ℝ) + (1 - 1 / 2) * 0 = 0
      ring, momentShare_zero]
  · show momentShare e3Config 1
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).step
      (runCorrectedSecondMoment (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1 0)
      (1 / 2 * expWeightedSum (1 / 2) (fun k => runL2Term (fun _ => e3Config) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) k 0) 1) = 10 / 33
    rw [e3_corrected, hs, expWeightedSum_one]
    show momentShare e3Config 1 1 (1 / 16)
      (1 / 2 * ((1 - 1 / 2) * (e3Config.regularization * (1 / 2)))) = 10 / 33
    unfold momentShare
    rw [sqrt_one_16]
    norm_num [e3Config]
  · rw [e3_coefficient, hp]
    norm_num

/-- The second parameter is `-73/264`: with every supplied vector zero, the second update
increases the magnitude from `1/8` to `73/264`, although the current L2 coefficient is
positive. -/
theorem e3_state_two :
    (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0 = -(73 / 264) := by
  obtain ⟨_, hp, -⟩ := e3_state_one
  obtain ⟨a, b, c, d⟩ := e3_shares
  have h := run_decrease_split (fun _ => e3Config) (fun _ => 1) (fun _ _ _ => 0)
    (initialAdamState (fun _ : Fin 1 => 1 / 2)) (1 / 2) 1 (fun _ _ => rfl) 0
  rw [a, b, c, d, hp] at h
  have h2 : (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0 =
      (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (1 + 1)).param 0 := rfl
  rw [h2]
  linarith

/-- Signed relative decreases, magnitude changes and the effect of regularization over the
run. First update: relative decrease `5/4`, magnitude change `-3/8`. Second update: relative
decrease `-40/33`, magnitude change `+5/33`. Without regularization the parameter stays at
`1/2` after both updates, so the difference at the second state is `205/264`. -/
theorem e3_three_quantities :
    (1 / 2 - (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0) / (1 / 2) = 5 / 4 ∧
      |(paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0| - |(1 / 2 : ℝ)| = -(3 / 8) ∧
      ((paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
            (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0 -
          (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
            (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0) /
        (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0 = -(40 / 33) ∧
      |(paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
            (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0| -
          |(paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
            (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0| = 5 / 33 ∧
      (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
            (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0 -
          (paperRun (fun _ => e3Config) (fun _ => 1) false (fun _ _ _ => 0)
            (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0 = 205 / 264 := by
  obtain ⟨_, hp, -⟩ := e3_state_one
  have h2 := e3_state_two
  have hz1 : (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
      (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).param 0 = 1 / 2 ∧
      (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).firstMoment 0 = 0 ∧
      (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1).secondMoment 0 = 0 := by
    show (adamL2Step {e3Config with regularization := 0} 1
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (fun _ => 0)).param 0 = 1 / 2 ∧
      (adamL2Step {e3Config with regularization := 0} 1
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (fun _ => 0)).firstMoment 0 = 0 ∧
      (adamL2Step {e3Config with regularization := 0} 1
        (initialAdamState (fun _ : Fin 1 => 1 / 2)) (fun _ => 0)).secondMoment 0 = 0
    refine ⟨?_, ?_, ?_⟩
    · rw [AdamInequivalence.adamL2_first_step_zero_input_param
        {e3Config with regularization := 0} 1 (fun _ : Fin 1 => 1 / 2)
        (by norm_num [e3Config]) (by norm_num [e3Config])]
      norm_num
    · rw [adamL2Step_firstMoment]
      norm_num [initialAdamState]
    · rw [adamL2Step_secondMoment]
      norm_num [initialAdamState]
  have hz2 : (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
      (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 2).param 0 = 1 / 2 := by
    obtain ⟨z1, zm, -⟩ := hz1
    show (adamL2Step {e3Config with regularization := 0} 1
      (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1)
      (fun _ => 0)).param 0 = 1 / 2
    rw [adamL2Step_param_of_bracket_zero {e3Config with regularization := 0} 1
      (paperRun (fun _ => {e3Config with regularization := 0}) (fun _ => 1) false
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1 / 2)) 1)
      (fun _ => 0) 0 (by rw [zm]; norm_num), z1]
    unfold currentL2Coeff currentL2Numerator
    norm_num
  rw [hp, h2, hz2]
  norm_num

/-- The statement that, in a coupled run with every supplied vector zero, a first step that
does not increase the magnitude is followed by a second step that does not increase it. -/
def ZeroInputSecondStepNoGrowth : Prop :=
  ∀ (c : AdamConfig) (η : ℝ) (θ : Vec 1),
    OrdinaryDomain c 0 → 0 < η → 0 < c.learningRate → 0 < c.regularization →
      |(paperRun (fun _ => c) (fun _ => η) false (fun _ _ _ => 0) (initialAdamState θ)
          1).param 0| ≤ |θ 0| →
      |(paperRun (fun _ => c) (fun _ => η) false (fun _ _ _ => 0) (initialAdamState θ)
          2).param 0| ≤
        |(paperRun (fun _ => c) (fun _ => η) false (fun _ _ _ => 0) (initialAdamState θ)
          1).param 0|

theorem not_zeroInputSecondStepNoGrowth : ¬ ZeroInputSecondStepNoGrowth := by
  intro h
  obtain ⟨_, hp, -⟩ := e3_state_one
  have h1 := h e3Config 1 (fun _ => 1 / 2) (by constructor <;> norm_num [e3Config])
    (by norm_num) (by norm_num [e3Config]) (by norm_num [e3Config])
    (by rw [hp]; norm_num)
  rw [hp, e3_state_two] at h1
  norm_num at h1

/-! ## A parameter at zero still moves -/

/-- `α = 2`, `β₁ = 1/2`, `β₂ = 1/3`, `ε = 1`, `λ = 1`. -/
def zeroConfig : AdamConfig := ⟨2, 1 / 2, 1 / 3, 1, 1⟩

theorem zeroRun_one :
    paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 1 =
      adamL2Step zeroConfig 1 (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0) := rfl

/-- The first update brings the parameter from `1` to `0`, with first moment `1/2` and second
moment `2/3`. -/
theorem zero_state_one :
    (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1)) 1).step = 1 ∧
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1)) 1).param 0 = 0 ∧
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
          (initialAdamState (fun _ : Fin 1 => 1)) 1).secondMoment 0 = 2 / 3 := by
  have hβ1 : zeroConfig.beta1 < 1 := by norm_num [zeroConfig]
  have hβ2 : zeroConfig.beta2 < 1 := by norm_num [zeroConfig]
  obtain ⟨_, _, hv, -⟩ :=
    adamL2_first_step_zero_input_moments zeroConfig 1 (fun _ : Fin 1 => 1) hβ1 hβ2 0
  rw [zeroRun_one]
  refine ⟨rfl, ?_, ?_⟩
  · rw [adamL2_first_step_zero_input_coeff zeroConfig 1 (fun _ : Fin 1 => 1) hβ1 hβ2 0]
    norm_num [firstStepL2Coeff, zeroConfig]
  · rw [hv]
    norm_num [zeroConfig]

/-- At the second update the current parameter is `0`, so the current L2 share vanishes; the
stored L2 share `4/9` is the whole decrease, and the parameter becomes `-4/9`. -/
theorem zero_param_moves :
    (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 1).param 0 = 0 ∧
      runPastL2Share (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) (1 / 2) 1 0 = 4 / 9 ∧
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 2).param 0 = -(4 / 9) := by
  obtain ⟨hs, hp, hv⟩ := zero_state_one
  have hw : runCorrectedSecondMoment (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1)) 1 0 = 1 / 4 := by
    show correctedSecondMoment zeroConfig 1
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 1) (fun _ => 0) 0 = 1 / 4
    rw [correctedSecondMoment_eq, hs, hp, hv]
    norm_num [zeroConfig]
  have hpast : runPastL2Share (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1)) (1 / 2) 1 0 = 4 / 9 := by
    show momentShare zeroConfig 1
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 1).step
      (runCorrectedSecondMoment (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) 1 0)
      (1 / 2 * expWeightedSum (1 / 2) (fun k => runL2Term (fun _ => zeroConfig) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => 1)) k 0) 1) = 4 / 9
    rw [hw, hs, expWeightedSum_one]
    show momentShare zeroConfig 1 1 (1 / 4)
      (1 / 2 * ((1 - 1 / 2) * (zeroConfig.regularization * 1))) = 4 / 9
    unfold momentShare
    rw [sqrt_one_4]
    norm_num [zeroConfig]
  refine ⟨hp, hpast, ?_⟩
  have h := run_decrease_of_param_zero (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
    (initialAdamState (fun _ : Fin 1 => 1)) (1 / 2) 1 (fun _ _ => rfl) 0 hp
  have hi : runInitialShare (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1)) (1 / 2) 1 0 = 0 := by
    unfold runInitialShare
    rw [show (initialAdamState (fun _ : Fin 1 => (1 : ℝ))).firstMoment 0 = 0 from rfl,
      mul_zero, momentShare_zero]
  have hsup : runSuppliedShare (fun _ => zeroConfig) (fun _ => 1) (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1)) (1 / 2) 1 0 = 0 := by
    unfold runSuppliedShare
    rw [show expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => zeroConfig) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => (1 : ℝ))) k 0) (1 + 1) = 0 by
      show expWeightedSum (1 / 2) (fun k => runSupplied (fun _ => zeroConfig) (fun _ => 1)
        (fun _ _ _ => 0) (initialAdamState (fun _ : Fin 1 => (1 : ℝ))) k 0) 2 = 0
      rw [expWeightedSum_two]
      show (1 - 1 / 2) * (1 / 2) * (0 : ℝ) + (1 - 1 / 2) * 0 = 0
      ring, momentShare_zero]
  rw [hi, hsup, hpast, hp] at h
  have h2 : (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
      (initialAdamState (fun _ : Fin 1 => 1)) 2).param 0 =
      (paperRun (fun _ => zeroConfig) (fun _ => 1) false (fun _ _ _ => 0)
        (initialAdamState (fun _ : Fin 1 => 1)) (1 + 1)).param 0 := rfl
  rw [h2]
  linarith

end AdamW.ShrinkageHistory.Checks
