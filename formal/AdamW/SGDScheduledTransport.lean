import AdamW.SGDArgminTransport
import AdamW.SGDMomentumLimit

/-!
# Algorithm 1: gradients of batch losses and scheduled transport of optimal coefficients

Source: arXiv:1711.05101v3, `iclr2019_crc.tex`. Proposition 1 (TeX lines 243-245) concerns
standard SGD on batch losses `f_t`. Algorithm 1 (TeX lines 266-283) adds a schedule multiplier
`η_t` and a momentum factor `β_1`.

Runs are the existing `paperSGDRun α β c η decoupled G θ`, used unchanged: `β` is the momentum
factor `β_1`, the initial momentum is zero, and `c` is the L2 coefficient when
`decoupled = false` and the decoupled decay coefficient when `decoupled = true`.

Index convention. `paperSGDRun ... (t + 1)` is one update of `paperSGDRun ... t` with the
multiplier `η t` and the supplied vector `G t x` at the current parameter `x`. Thus
`paperSGDRun ... t` is the paper's pair `θ_t`, `m_t`, while `η t` and `G t` are the paper's
`η_{t+1}` and `∇f_{t+1}` (TeX lines 274-279). In particular `η 0` is the paper's `η_1`; the
initial value `η_{t=0}` of TeX line 272 enters no update.

Contents.
* Gradients of batch losses. The supplied vectors of a field `G` are gradients of the batch
  losses `f` when `G t x` is a gradient of `f t` at `x`, in the sense of the existing
  `HasGradientAt`, for all `t` and `x`. `zeroLoss_hasGradientAt` derives from
  `hasFDerivAt_const` that the zero loss has gradient zero. `no_universal_l2_coefficient_gradient`
  (nonzero momentum factor, any learning rate) and
  `no_universal_l2_coefficient_gradient_of_zero_rate` (learning rate zero, any momentum factor)
  state the two obstructions of `AdamW.SGDMomentumLimit` with the correspondence required only
  on fields whose vectors are gradients of the batch losses, which is a stronger statement;
  they are proved from this witness and the step equations.
  `universal_l2_coefficient_gradient_iff` is the exact condition for a constant multiplier.
* Momentum zero, any common schedule. `paperL2Minimizers_image_div` transports all optimal
  coefficients along `lam ↦ lam / α`. It is derived with `minimizerSet_image` from the run
  equality `zero_momentum_param_run_eq`, not from a premise relating scores. Ties,
  nonattainment, empty domains, exactly matched domains, finite grids and rational criteria
  are treated as in `AdamW.SGDArgminTransport`.
* Proposition 1 with a schedule. At momentum zero, when the supplied vectors are gradients of
  the batch losses `f t`, the decoupled run has the parameters of the run without L2 term or
  decay whose supplied vectors are gradients of `f t + quadraticPotential (fun _ => lam / α)`
  (`scheduled_proposition1` and its step forms), and `scheduled_regularized_minimizers` states
  the transport for these runs.
* Momentum zero and multiplier one. `paperL2Params_one_eq_l2Run` and
  `paperDecayParams_one_eq_decayRun` identify the parameter trajectories with the runs `l2Run`
  and `decayRun` of `AdamW.SGDArgminTransport`, `paperL2Minimizers_one_eq` and
  `paperDecayMinimizers_one_eq` identify the minimizer sets, and
  `l2Minimizers_image_div_at_multiplier_one` obtains the transport of that module from
  `paperL2Minimizers_image_div`.

Criteria are functions of the parameter trajectory and do not depend on the coefficient label.
Not covered: the transport with momentum, for which the checks module gives a failing
instance; correspondences other than a constant L2 coefficient; floating-point or released
code; and historical training settings.
-/

noncomputable section

namespace AdamW.SGDScheduledTransport

open AdamW.SGDArgminTransport AdamW.SGDMomentumLimit

variable {n : ℕ}

/-! ## The zero batch loss -/

/-- The dot-product functional of the zero vector is zero. -/
theorem dotFunctional_zero : dotFunctional (0 : Vec n) = 0 := by
  simp [dotFunctional]

/-- **Zero-loss witness.** The constant batch loss `0` has gradient `0` at every point: its
Fréchet derivative is zero by `hasFDerivAt_const`. -/
theorem zeroLoss_hasGradientAt (x : Vec n) :
    HasGradientAt (fun _ : Vec n => (0 : ℝ)) 0 x := by
  unfold HasGradientAt
  rw [dotFunctional_zero]
  exact hasFDerivAt_const 0 x

/-- The vectors of the zero supplied field `zeroField` are gradients of the zero losses. -/
theorem zeroField_hasGradientAt (t : ℕ) (x : Vec n) :
    HasGradientAt (fun _ : Vec n => (0 : ℝ)) (zeroField t x) x := by
  have h : zeroField t x = (0 : Vec n) := rfl
  rw [h]
  exact zeroLoss_hasGradientAt x

/-! ## Gradients of batch losses: the obstructions -/

/-- On the witness run (constant initial parameter one, zero field), equal parameters after
the first update force `η 0 * (α * μ) = η 0 * lam`. -/
theorem zeroField_first_step_forces (hn : 0 < n) {α β μ lam : ℝ} {η : ℕ → ℝ}
    (h1 : (paperSGDRun α β μ η false zeroField (fun _ : Fin n => (1 : ℝ)) 1).param =
      (paperSGDRun α β lam η true zeroField (fun _ : Fin n => (1 : ℝ)) 1).param) :
    η 0 * (α * μ) = η 0 * lam := by
  have e1 : (1 - η 0 * α * μ) * 1 = (1 - η 0 * lam) * 1 := by
    have h1' := congrFun h1 ⟨0, hn⟩
    rwa [l2_zeroField_one, wd_zeroField_one] at h1'
  linear_combination -e1

/-- On the same witness run, with `η 0 ≠ 0`, equal parameters after one and after two updates
force `α * μ = lam` and `β * (η 0 * lam) = 0`. -/
theorem zeroField_two_steps_force (hn : 0 < n) {α β μ lam : ℝ} {η : ℕ → ℝ} (hη0 : η 0 ≠ 0)
    (h1 : (paperSGDRun α β μ η false zeroField (fun _ : Fin n => (1 : ℝ)) 1).param =
      (paperSGDRun α β lam η true zeroField (fun _ : Fin n => (1 : ℝ)) 1).param)
    (h2 : (paperSGDRun α β μ η false zeroField (fun _ : Fin n => (1 : ℝ)) 2).param =
      (paperSGDRun α β lam η true zeroField (fun _ : Fin n => (1 : ℝ)) 2).param) :
    α * μ = lam ∧ β * (η 0 * lam) = 0 := by
  have hαμ : α * μ = lam := mul_left_cancel₀ hη0 (zeroField_first_step_forces hn h1)
  have e2 : ((1 - η 1 * α * μ) * (1 - η 0 * α * μ) - β * (η 0 * α * μ)) * 1 =
      (1 - η 1 * lam) * (1 - η 0 * lam) * 1 := by
    have h2' := congrFun h2 ⟨0, hn⟩
    rwa [l2_zeroField_two, wd_zeroField_two] at h2'
  refine ⟨hαμ, ?_⟩
  linear_combination -e2 + (η 0 * η 1 * (α * μ + lam) - η 0 - η 1 - β * η 0) * hαμ

/-- **Gradients of batch losses, nonzero momentum factor.** For positive dimension, `β ≠ 0` and
`η 0 * lam ≠ 0`, no single L2 coefficient `μ` makes the parameter trajectory equal to the
decoupled one for every initial parameter, every sequence of batch losses `f` and every field
`G` with `G t x` a gradient of `f t` at `x` for all `t` and `x`. The learning rate `α` is
arbitrary, including `0`, and the schedule is arbitrary apart from `η 0 * lam ≠ 0`. The
witness is the zero loss with its gradient field, started from the constant parameter one. -/
theorem no_universal_l2_coefficient_gradient (hn : 0 < n) (α β lam : ℝ) (η : ℕ → ℝ)
    (hβ : β ≠ 0) (hηlam : η 0 * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec n) (f : ℕ → Vec n → ℝ) (G : ℕ → Vec n → Vec n),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun α β μ η false G θ t).param = (paperSGDRun α β lam η true G θ t).param := by
  rintro ⟨μ, h⟩
  have hw := h (fun _ => 1) (fun _ _ => 0) zeroField zeroField_hasGradientAt
  obtain ⟨-, hzero⟩ := zeroField_two_steps_force hn (left_ne_zero_of_mul hηlam) (hw 1) (hw 2)
  exact mul_ne_zero hβ hηlam hzero

/-- **Gradients of batch losses, learning rate zero.** For positive dimension, at `α = 0` with
`η 0 * lam ≠ 0` no L2 coefficient works on the fields whose vectors are gradients of the batch
losses, for any momentum factor, including `0`. -/
theorem no_universal_l2_coefficient_gradient_of_zero_rate (hn : 0 < n) (β lam : ℝ)
    (η : ℕ → ℝ) (hηlam : η 0 * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec n) (f : ℕ → Vec n → ℝ) (G : ℕ → Vec n → Vec n),
      (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
        (paperSGDRun 0 β μ η false G θ t).param = (paperSGDRun 0 β lam η true G θ t).param := by
  rintro ⟨μ, h⟩
  have h1 := zeroField_first_step_forces hn
    (h (fun _ => 1) (fun _ _ => 0) zeroField zeroField_hasGradientAt 1)
  exact hηlam (by linear_combination -h1)

/-- **Exact condition for gradients of batch losses.** For a constant multiplier `η`, a single
L2 coefficient reproducing every decoupled parameter trajectory on the fields whose vectors are
gradients of the batch losses exists exactly when `n = 0`, `η * lam = 0`, or `β = 0` with
`α ≠ 0`. -/
theorem universal_l2_coefficient_gradient_iff (α β lam η : ℝ) :
    (∃ μ : ℝ, ∀ (θ : Vec n) (f : ℕ → Vec n → ℝ) (G : ℕ → Vec n → Vec n),
        (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
          (paperSGDRun α β μ (fun _ => η) false G θ t).param =
            (paperSGDRun α β lam (fun _ => η) true G θ t).param) ↔
      n = 0 ∨ η * lam = 0 ∨ (β = 0 ∧ α ≠ 0) := by
  constructor
  · rintro ⟨μ, hμ⟩
    by_contra hcon
    have hn : n ≠ 0 := fun h => hcon (Or.inl h)
    have hηlam : η * lam ≠ 0 := fun h => hcon (Or.inr (Or.inl h))
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    by_cases hβ : β = 0
    · have hα : α = 0 := by
        by_contra hα
        exact hcon (Or.inr (Or.inr ⟨hβ, hα⟩))
      subst hα
      exact no_universal_l2_coefficient_gradient_of_zero_rate hn' β lam (fun _ => η) hηlam
        ⟨μ, hμ⟩
    · exact no_universal_l2_coefficient_gradient hn' α β lam (fun _ => η) hβ hηlam ⟨μ, hμ⟩
  · intro h
    obtain ⟨μ, hμ⟩ := (universal_l2_coefficient_iff α β lam η).mpr h
    exact ⟨μ, fun θ _ G _ t => hμ θ G t⟩

/-- For a constant multiplier, requiring the correspondence only on the fields whose vectors are
gradients of the batch losses does not change whether a single L2 coefficient exists. -/
theorem universal_l2_coefficient_gradient_iff_fields (α β lam η : ℝ) :
    (∃ μ : ℝ, ∀ (θ : Vec n) (f : ℕ → Vec n → ℝ) (G : ℕ → Vec n → Vec n),
        (∀ t x, HasGradientAt (f t) (G t x) x) → ∀ t : ℕ,
          (paperSGDRun α β μ (fun _ => η) false G θ t).param =
            (paperSGDRun α β lam (fun _ => η) true G θ t).param) ↔
      ∃ μ : ℝ, ∀ (θ : Vec n) (G : ℕ → Vec n → Vec n) (t : ℕ),
        (paperSGDRun α β μ (fun _ => η) false G θ t).param =
          (paperSGDRun α β lam (fun _ => η) true G θ t).param :=
  (universal_l2_coefficient_gradient_iff α β lam η).trans
    (universal_l2_coefficient_iff α β lam η).symm

/-! ## Parameter trajectories of Algorithm 1 -/

/-- Parameter trajectory of Algorithm 1 with L2 coefficient `μ`: `paperSGDRun` with
`decoupled = false`, momentum factor `β`, schedule `η`, field `G` and initial parameter `θ`. -/
def paperL2Params (α β : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (μ : ℝ) :
    ℕ → Vec n :=
  fun t => (paperSGDRun α β μ η false G θ t).param

/-- Parameter trajectory of Algorithm 1 with decoupled decay coefficient `lam`. -/
def paperDecayParams (α β : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (lam : ℝ) :
    ℕ → Vec n :=
  fun t => (paperSGDRun α β lam η true G θ t).param

/-! ## Momentum zero: equal parameter trajectories for any common schedule -/

/-- `zero_momentum_param_run_eq` as an equality of whole parameter trajectories. -/
theorem paperL2Params_eq_of_mul {α μ lam : ℝ} (h : α * μ = lam) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperL2Params α 0 η G θ μ = paperDecayParams α 0 η G θ lam :=
  funext fun t => zero_momentum_param_run_eq α μ lam η h G θ t

/-- The coefficient `lam / α`, for `α ≠ 0`. -/
theorem paperL2Params_div_eq (α lam : ℝ) (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) : paperL2Params α 0 η G θ (lam / α) = paperDecayParams α 0 η G θ lam :=
  paperL2Params_eq_of_mul (mul_div_cancel₀ lam hα) η G θ

/-- Read through `μ ↦ α * μ`, for every `α`, including `0`. -/
theorem paperL2Params_eq_decayParams_mul (α μ : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) : paperL2Params α 0 η G θ μ = paperDecayParams α 0 η G θ (α * μ) :=
  paperL2Params_eq_of_mul rfl η G θ

/-- A criterion evaluated on equal parameter trajectories has equal values. -/
theorem paper_decay_criterion_eq {δ : Type*} (criterion : (ℕ → Vec n) → δ) (α : ℝ)
    (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (lam : ℝ) :
    criterion (paperDecayParams α 0 η G θ lam) =
      criterion (paperL2Params α 0 η G θ (lam / α)) := by
  rw [paperL2Params_div_eq α lam hα η G θ]

/-! ## Proposition 1 with a schedule -/

/-- The L2 run with coefficient `μ` is the run with coefficient `0` on the field
`G t x + μ x`, for every momentum factor and schedule, as an equality of complete states:
in Algorithm 1 the L2 term enters only through the supplied vector (TeX line 276). -/
theorem l2_run_eq_regularized_field_run (α β μ : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) (t : ℕ) :
    paperSGDRun α β μ η false G θ t =
      paperSGDRun α β 0 η false (fun k x => G k x + fun i => μ * x i) θ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [paperSGDRun_succ, paperSGDRun_succ, ← ih]
    apply momentumState_ext
    · funext i
      rw [l2Step_param, l2Step_param]
      simp only [Pi.add_apply]
      ring
    · funext i
      rw [l2Step_momentum, l2Step_momentum]
      simp only [Pi.add_apply]
      ring

/-- The same for parameter trajectories. -/
theorem paperL2Params_regularized_field (α β μ : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) :
    paperL2Params α β η (fun k x => G k x + fun i => μ * x i) θ 0 =
      paperL2Params α β η G θ μ :=
  funext fun t =>
    congrArg MomentumState.param (l2_run_eq_regularized_field_run α β μ η G θ t).symm

/-- If `G t x` is a gradient of the batch loss `f t` at `x`, then `G t x + μ x` is a gradient of
the regularized batch loss `f t + quadraticPotential (fun _ => μ)` at `x`. -/
theorem regularized_field_hasGradientAt {f : ℕ → Vec n → ℝ} {G : ℕ → Vec n → Vec n}
    (hG : ∀ t x, HasGradientAt (f t) (G t x) x) (μ : ℝ) (t : ℕ) (x : Vec n) :
    HasGradientAt (fun y => f t y + quadraticPotential (fun _ => μ) y)
      (G t x + fun i => μ * x i) x :=
  regularized_hasGradientAt (hG t x) (fun _ => μ)

/-- **One L2 step at momentum zero.** If the supplied vector at the current parameter is a
gradient of the batch loss `f t`, the next parameter is a plain step of size `η t * α` along a
gradient of the regularized batch loss `f t + quadraticPotential (fun _ => μ)`. -/
theorem paperL2_step_regularized_gradient {f : ℕ → Vec n → ℝ} (α μ : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ)
    (hgrad : HasGradientAt (f t) (G t (paperL2Params α 0 η G θ μ t))
      (paperL2Params α 0 η G θ μ t)) :
    HasGradientAt (fun x => f t x + quadraticPotential (fun _ => μ) x)
        (G t (paperL2Params α 0 η G θ μ t) + fun i => μ * paperL2Params α 0 η G θ μ t i)
        (paperL2Params α 0 η G θ μ t) ∧
      paperL2Params α 0 η G θ μ (t + 1) =
        fun i => paperL2Params α 0 η G θ μ t i - (η t * α) *
          (G t (paperL2Params α 0 η G θ μ t) + fun j => μ * paperL2Params α 0 η G θ μ t j) i := by
  refine ⟨regularized_hasGradientAt hgrad (fun _ => μ), ?_⟩
  funext i
  show (paperSGDRun α 0 μ η false G θ (t + 1)).param i =
    (paperSGDRun α 0 μ η false G θ t).param i - (η t * α) *
      (G t (paperSGDRun α 0 μ η false G θ t).param i +
        μ * (paperSGDRun α 0 μ η false G θ t).param i)
  rw [paperSGDRun_succ, l2Step_param]
  ring

/-- **One decoupled step at momentum zero (Proposition 1 with a schedule).** If the supplied
vector at the current parameter is a gradient of the batch loss `f t`, the next parameter is a
plain step of size `η t * α` along a gradient of the batch loss regularized with coefficient
`lam / α`. -/
theorem paperDecay_step_regularized_gradient {f : ℕ → Vec n → ℝ} (α lam : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ)
    (hgrad : HasGradientAt (f t) (G t (paperDecayParams α 0 η G θ lam t))
      (paperDecayParams α 0 η G θ lam t)) :
    HasGradientAt (fun x => f t x + quadraticPotential (fun _ => lam / α) x)
        (G t (paperDecayParams α 0 η G θ lam t) +
          fun i => (lam / α) * paperDecayParams α 0 η G θ lam t i)
        (paperDecayParams α 0 η G θ lam t) ∧
      paperDecayParams α 0 η G θ lam (t + 1) =
        fun i => paperDecayParams α 0 η G θ lam t i - (η t * α) *
          (G t (paperDecayParams α 0 η G θ lam t) +
            fun j => (lam / α) * paperDecayParams α 0 η G θ lam t j) i := by
  refine ⟨regularized_hasGradientAt hgrad (fun _ => lam / α), ?_⟩
  funext i
  have hc : α * (lam / α) = lam := mul_div_cancel₀ lam hα
  show (paperSGDRun α 0 lam η true G θ (t + 1)).param i =
    (paperSGDRun α 0 lam η true G θ t).param i - (η t * α) *
      (G t (paperSGDRun α 0 lam η true G θ t).param i +
        lam / α * (paperSGDRun α 0 lam η true G θ t).param i)
  rw [paperSGDRun_succ, wdStep_param]
  linear_combination (η t * (paperSGDRun α 0 lam η true G θ t).param i) * hc

/-- **Proposition 1 with a schedule, whole run.** At momentum zero, with a field `G` whose
vectors `G t x` are gradients of the batch losses `f t`, any schedule and `α ≠ 0`: the supplied
vectors `G t x + (lam / α) x` are
gradients of the regularized batch losses `f t + quadraticPotential (fun _ => lam / α)`, and
the run on them without L2 term or decay has the parameter trajectory of the decoupled run on
`G` with decay `lam`. -/
theorem scheduled_proposition1 {f : ℕ → Vec n → ℝ} {G : ℕ → Vec n → Vec n}
    (hG : ∀ t x, HasGradientAt (f t) (G t x) x) (α lam : ℝ) (hα : α ≠ 0) (η : ℕ → ℝ)
    (θ : Vec n) :
    (∀ t x, HasGradientAt (fun y => f t y + quadraticPotential (fun _ => lam / α) y)
        (G t x + fun i => (lam / α) * x i) x) ∧
      ∀ t, (paperSGDRun α 0 0 η false (fun k x => G k x + fun i => (lam / α) * x i) θ t).param =
        (paperSGDRun α 0 lam η true G θ t).param :=
  ⟨regularized_field_hasGradientAt hG (lam / α),
    fun t => (congrArg MomentumState.param
      (l2_run_eq_regularized_field_run α 0 (lam / α) η G θ t)).symm.trans
        (zero_momentum_param_run_eq_div α lam hα η G θ t)⟩

/-! ## Minimizer sets of Algorithm 1 -/

section Minimizers

variable {γ : Type*} [LE γ]

/-- All L2 coefficients in the declared domain `E` whose own parameter trajectory minimizes
`criterion`. Every tie is retained. -/
def paperL2Minimizers (criterion : (ℕ → Vec n) → γ) (α β : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (E : Set ℝ) : Set ℝ :=
  minimizerSet E fun μ => criterion (paperL2Params α β η G θ μ)

/-- All decay coefficients in the declared domain `D` whose own parameter trajectory minimizes
`criterion`. -/
def paperDecayMinimizers (criterion : (ℕ → Vec n) → γ) (α β : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) : Set ℝ :=
  minimizerSet D fun lam => criterion (paperDecayParams α β η G θ lam)

theorem mem_paperL2Minimizers_iff {criterion : (ℕ → Vec n) → γ} {α β : ℝ} {η : ℕ → ℝ}
    {G : ℕ → Vec n → Vec n} {θ : Vec n} {E : Set ℝ} {μ : ℝ} :
    μ ∈ paperL2Minimizers criterion α β η G θ E ↔
      μ ∈ E ∧ ∀ ν ∈ E, criterion (paperL2Params α β η G θ μ) ≤
        criterion (paperL2Params α β η G θ ν) :=
  Iff.rfl

theorem mem_paperDecayMinimizers_iff {criterion : (ℕ → Vec n) → γ} {α β : ℝ} {η : ℕ → ℝ}
    {G : ℕ → Vec n → Vec n} {θ : Vec n} {D : Set ℝ} {lam : ℝ} :
    lam ∈ paperDecayMinimizers criterion α β η G θ D ↔
      lam ∈ D ∧ ∀ j ∈ D, criterion (paperDecayParams α β η G θ lam) ≤
        criterion (paperDecayParams α β η G θ j) :=
  Iff.rfl

/-! ### Transport at momentum zero -/

/-- **Scheduled transport of all optimal coefficients.** At momentum zero, for any common
schedule `η`, field, initial parameter and `α ≠ 0`, the L2 coefficients minimizing a criterion
of their own parameter trajectory over the matched domain `(fun lam => lam / α) '' D` are
exactly the images `lam / α` of the decay coefficients minimizing the same criterion of their
own decoupled trajectory over `D`. -/
theorem paperL2Minimizers_image_div (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ D := by
  unfold paperL2Minimizers paperDecayMinimizers
  apply minimizerSet_image
  intro lam
  exact paper_decay_criterion_eq criterion α hα η G θ lam

/-- The same read from the L2 side through `μ ↦ α * μ`, for every `α`, including `0`. -/
theorem paperDecayMinimizers_image_mul (criterion : (ℕ → Vec n) → γ) (α : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (E : Set ℝ) :
    paperDecayMinimizers criterion α 0 η G θ ((fun μ => α * μ) '' E) =
      (fun μ => α * μ) '' paperL2Minimizers criterion α 0 η G θ E := by
  unfold paperL2Minimizers paperDecayMinimizers
  apply minimizerSet_image
  intro μ
  show criterion (paperL2Params α 0 η G θ μ) = criterion (paperDecayParams α 0 η G θ (α * μ))
  rw [paperL2Params_eq_decayParams_mul α μ η G θ]

/-- Pointwise form over matched domains. -/
theorem div_mem_paperL2Minimizers_iff (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) (lam : ℝ) :
    lam / α ∈ paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) ↔
      lam ∈ paperDecayMinimizers criterion α 0 η G θ D := by
  rw [paperL2Minimizers_image_div criterion α hα η G θ D]
  exact (div_coefficient_injective hα).mem_set_image

/-- Pointwise form read from the L2 side. -/
theorem mul_mem_paperDecayMinimizers_iff (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (E : Set ℝ) (μ : ℝ) :
    α * μ ∈ paperDecayMinimizers criterion α 0 η G θ ((fun μ => α * μ) '' E) ↔
      μ ∈ paperL2Minimizers criterion α 0 η G θ E := by
  rw [paperDecayMinimizers_image_mul criterion α η G θ E]
  exact (mul_right_injective₀ hα).mem_set_image

/-- The criterion evaluated at one horizon `T`. -/
theorem paper_horizon_minimizers_image_div (φ : Vec n → γ) (T : ℕ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    minimizerSet ((fun lam => lam / α) '' D) (fun μ => φ (paperL2Params α 0 η G θ μ T)) =
      (fun lam => lam / α) ''
        minimizerSet D (fun lam => φ (paperDecayParams α 0 η G θ lam T)) :=
  paperL2Minimizers_image_div (fun run => φ (run T)) α hα η G θ D

/-- All real coefficients on both sides. -/
theorem paperL2Minimizers_univ (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperL2Minimizers criterion α 0 η G θ Set.univ =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ Set.univ := by
  have h := paperL2Minimizers_image_div criterion α hα η G θ Set.univ
  rwa [image_div_univ hα] at h

/-- Nonnegative coefficients on both sides, for a positive learning rate. -/
theorem paperL2Minimizers_nonneg (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : 0 < α)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperL2Minimizers criterion α 0 η G θ (Set.Ici 0) =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ (Set.Ici 0) := by
  have h := paperL2Minimizers_image_div criterion α hα.ne' η G θ (Set.Ici 0)
  rwa [image_div_Ici_zero hα] at h

/-! ### Ties, nonattainment and empty domains -/

/-- An empty declared domain has no minimizer, for every momentum factor. -/
theorem paperDecayMinimizers_empty (criterion : (ℕ → Vec n) → γ) (α β : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperDecayMinimizers criterion α β η G θ ∅ = ∅ :=
  minimizerSet_empty _

theorem paperL2Minimizers_empty (criterion : (ℕ → Vec n) → γ) (α β : ℝ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperL2Minimizers criterion α β η G θ ∅ = ∅ :=
  minimizerSet_empty _

/-- No optimal coefficient exists on one side exactly when none exists on the other. -/
theorem paperL2Minimizers_eq_empty_iff (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) = ∅ ↔
      paperDecayMinimizers criterion α 0 η G θ D = ∅ := by
  rw [paperL2Minimizers_image_div criterion α hα η G θ D, Set.image_eq_empty]

/-- The number of tied optimal coefficients, possibly infinite, is the same on both sides. -/
theorem paperL2Minimizers_encard (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    (paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D)).encard =
      (paperDecayMinimizers criterion α 0 η G θ D).encard := by
  rw [paperL2Minimizers_image_div criterion α hα η G θ D]
  exact (div_coefficient_injective hα).encard_image _

/-- A unique optimal decay value corresponds exactly to a unique optimal L2 value. -/
theorem paperL2Minimizers_eq_singleton_iff (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) (lamStar : ℝ) :
    paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) = {lamStar / α} ↔
      paperDecayMinimizers criterion α 0 η G θ D = {lamStar} := by
  rw [paperL2Minimizers_image_div criterion α hα η G θ D]
  constructor
  · intro h
    apply (div_coefficient_injective hα).image_injective
    rw [h, Set.image_singleton]
  · intro h
    rw [h, Set.image_singleton]

/-! ### Separately declared and exactly matched domains -/

/-- Separately declared domains with an explicit correspondence hypothesis. -/
theorem paperL2Minimizers_of_domain_eq (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) {D E : Set ℝ}
    (hDE : E = (fun lam => lam / α) '' D) :
    paperL2Minimizers criterion α 0 η G θ E =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ D := by
  rw [hDE]
  exact paperL2Minimizers_image_div criterion α hα η G θ D

/-- Forward transfer with a separately declared L2 domain `E`: besides membership of
`lam / α`, every declared L2 alternative must have its decay counterpart declared. -/
theorem div_mem_paperL2Minimizers_of_subset (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) {D E : Set ℝ} {lam : ℝ}
    (hlam : lam ∈ paperDecayMinimizers criterion α 0 η G θ D) (hmem : lam / α ∈ E)
    (hE : E ⊆ (fun lam => lam / α) '' D) :
    lam / α ∈ paperL2Minimizers criterion α 0 η G θ E := by
  obtain ⟨-, hmin⟩ := mem_paperDecayMinimizers_iff.mp hlam
  refine mem_paperL2Minimizers_iff.mpr ⟨hmem, fun ν hν => ?_⟩
  obtain ⟨j, hj, rfl⟩ := hE hν
  show criterion (paperL2Params α 0 η G θ (lam / α)) ≤
    criterion (paperL2Params α 0 η G θ (j / α))
  rw [paperL2Params_div_eq α lam hα η G θ, paperL2Params_div_eq α j hα η G θ]
  exact hmin j hj

/-- Backward transfer with a separately declared L2 domain `E`: besides membership of `lam`,
every declared decay alternative must have its L2 counterpart declared. -/
theorem mem_paperDecayMinimizers_of_subset (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) {D E : Set ℝ} {lam : ℝ}
    (hlam : lam / α ∈ paperL2Minimizers criterion α 0 η G θ E) (hmem : lam ∈ D)
    (hD : (fun lam => lam / α) '' D ⊆ E) :
    lam ∈ paperDecayMinimizers criterion α 0 η G θ D := by
  obtain ⟨-, hmin⟩ := mem_paperL2Minimizers_iff.mp hlam
  refine mem_paperDecayMinimizers_iff.mpr ⟨hmem, fun j hj => ?_⟩
  have hj' := hmin (j / α) (hD (Set.mem_image_of_mem (fun lam => lam / α) hj))
  rwa [paperL2Params_div_eq α lam hα η G θ, paperL2Params_div_eq α j hα η G θ] at hj'

/-- **Exactly matched domains.** The pointwise transport holds for every real-valued criterion
of the parameter trajectory exactly when `E = (fun lam => lam / α) '' D`; the constant
criteria already force the domain equation. -/
theorem paper_forall_criteria_transport_iff (α : ℝ) (hα : α ≠ 0) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (D E : Set ℝ) :
    (∀ (criterion : (ℕ → Vec n) → ℝ) (lam : ℝ),
        lam / α ∈ paperL2Minimizers criterion α 0 η G θ E ↔
          lam ∈ paperDecayMinimizers criterion α 0 η G θ D) ↔
      E = (fun lam => lam / α) '' D := by
  constructor
  · intro h
    ext μ
    rw [mem_image_div_iff hα D μ]
    have hμ := h (fun _ => 0) (α * μ)
    rw [mul_div_cancel_left₀ μ hα, mem_paperL2Minimizers_iff,
      mem_paperDecayMinimizers_iff] at hμ
    constructor
    · intro hE
      exact (hμ.mp ⟨hE, fun _ _ => le_rfl⟩).1
    · intro hD
      exact (hμ.mpr ⟨hD, fun _ _ => le_rfl⟩).1
  · rintro rfl criterion lam
    exact div_mem_paperL2Minimizers_iff criterion α hα η G θ D lam

/-! ### Declared finite grids -/

/-- Finite grids: the matched L2 grid is `grid.image (fun lam => lam / α)`. -/
theorem paperL2Minimizers_finset_image (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (grid : Finset ℝ) :
    paperL2Minimizers criterion α 0 η G θ ↑(grid.image fun lam => lam / α) =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ ↑grid := by
  rw [Finset.coe_image]
  exact paperL2Minimizers_image_div criterion α hα η G θ ↑grid

/-- Two separately declared finite grids with an explicit correspondence hypothesis. -/
theorem paperL2Minimizers_of_finset_eq (criterion : (ℕ → Vec n) → γ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) {decayGrid l2Grid : Finset ℝ}
    (hgrid : l2Grid = decayGrid.image fun lam => lam / α) :
    paperL2Minimizers criterion α 0 η G θ ↑l2Grid =
      (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ ↑decayGrid := by
  rw [hgrid]
  exact paperL2Minimizers_finset_image criterion α hα η G θ decayGrid

/-- For two declared finite grids, criterion-independent pointwise transport holds exactly when
the L2 grid is the image of the decay grid. -/
theorem paper_finset_transport_iff (α : ℝ) (hα : α ≠ 0) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n)
    (θ : Vec n) (decayGrid l2Grid : Finset ℝ) :
    (∀ (criterion : (ℕ → Vec n) → ℝ) (lam : ℝ),
        lam / α ∈ paperL2Minimizers criterion α 0 η G θ ↑l2Grid ↔
          lam ∈ paperDecayMinimizers criterion α 0 η G θ ↑decayGrid) ↔
      l2Grid = decayGrid.image fun lam => lam / α := by
  rw [paper_forall_criteria_transport_iff α hα η G θ ↑decayGrid ↑l2Grid, ← Finset.coe_image,
    Finset.coe_inj]

/-! ### The conditional reading of TeX line 249, with a schedule -/

/-- TeX line 249 read as a conditional, at momentum zero with any common schedule. If at every
learning rate in `rates` the decay minimizer set over the common domain `D` is the same set `S`
(an explicit hypothesis about the decoupled runs, not derived here), then at each such rate the
L2 minimizer set over the matched domain is `S` divided by that rate. -/
theorem paperL2Minimizers_of_rate_independent (criterion : (ℕ → Vec n) → γ) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (D S rates : Set ℝ) (hrates : ∀ α ∈ rates, α ≠ 0)
    (hcommon : ∀ α ∈ rates, paperDecayMinimizers criterion α 0 η G θ D = S) :
    ∀ α ∈ rates, paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) =
      (fun lam => lam / α) '' S := by
  intro α hα
  rw [paperL2Minimizers_image_div criterion α (hrates α hα) η G θ D, hcommon α hα]

/-- Unique-optimum form. If `lamStar` is the unique optimal decay value over `D` at every rate in
`rates` (an explicit hypothesis), then at each such rate the unique optimal L2 value over the
matched domain is `lamStar / α`, and for `lamStar ≠ 0` these values differ between rates. -/
theorem unique_paperL2_optimum_of_rate_independent (criterion : (ℕ → Vec n) → γ)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D rates : Set ℝ) (lamStar : ℝ)
    (hrates : ∀ α ∈ rates, α ≠ 0)
    (hcommon : ∀ α ∈ rates, paperDecayMinimizers criterion α 0 η G θ D = {lamStar}) :
    (∀ α ∈ rates, paperL2Minimizers criterion α 0 η G θ ((fun lam => lam / α) '' D) =
        {lamStar / α}) ∧
      (lamStar ≠ 0 → ∀ α₁ ∈ rates, ∀ α₂ ∈ rates, α₁ ≠ α₂ → lamStar / α₁ ≠ lamStar / α₂) := by
  refine ⟨fun α hα => ?_, fun hlam α₁ _ α₂ _ hne => div_ne_div_of_ne hlam hne⟩
  exact (paperL2Minimizers_eq_singleton_iff criterion α (hrates α hα) η G θ D lamStar).mpr
    (hcommon α hα)

/-! ### Gradients of batch losses -/

/-- **Proposition 1 with a schedule, optimal coefficients.** At momentum zero, with a field
`G` whose vectors `G t x` are gradients of the batch losses `f t`, any schedule and `α ≠ 0`:
for every coefficient `μ` the
supplied vectors `G t x + μ x` are gradients of `f t + quadraticPotential (fun _ => μ)`, and over
the matched domain the coefficients whose run on these vectors, without L2 term or decay,
minimizes the criterion are exactly the images `lam / α` of the optimal decay coefficients of
the decoupled runs on `G`. -/
theorem scheduled_regularized_minimizers {f : ℕ → Vec n → ℝ} {G : ℕ → Vec n → Vec n}
    (hG : ∀ t x, HasGradientAt (f t) (G t x) x) (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (hα : α ≠ 0) (η : ℕ → ℝ) (θ : Vec n) (D : Set ℝ) :
    (∀ (μ : ℝ) t x, HasGradientAt (fun y => f t y + quadraticPotential (fun _ => μ) y)
        (G t x + fun i => μ * x i) x) ∧
      minimizerSet ((fun lam => lam / α) '' D)
          (fun μ => criterion (paperL2Params α 0 η (fun k x => G k x + fun i => μ * x i) θ 0)) =
        (fun lam => lam / α) '' paperDecayMinimizers criterion α 0 η G θ D := by
  refine ⟨fun μ => regularized_field_hasGradientAt hG μ, ?_⟩
  unfold paperDecayMinimizers
  apply minimizerSet_image
  intro lam
  show criterion (paperDecayParams α 0 η G θ lam) =
    criterion (paperL2Params α 0 η (fun k x => G k x + fun i => lam / α * x i) θ 0)
  rw [paperL2Params_regularized_field, paperL2Params_div_eq α lam hα η G θ]

end Minimizers

/-! ## Finite grids with exact rational criteria -/

/-- Finite-grid transport at momentum zero with the existing `ExperimentComparisons.minimizers`
and an exact rational criterion of the parameter trajectory. -/
theorem paper_minimizers_image_div (criterion : (ℕ → Vec n) → ℚ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (grid : Finset ℝ) :
    ExperimentComparisons.minimizers (grid.image fun lam => lam / α)
        (fun μ => criterion (paperL2Params α 0 η G θ μ)) =
      (ExperimentComparisons.minimizers grid
        fun lam => criterion (paperDecayParams α 0 η G θ lam)).image fun lam => lam / α := by
  apply minimizers_image
  intro lam
  exact paper_decay_criterion_eq criterion α hα η G θ lam

/-- Pointwise form with the existing `IsMinimizer` predicate. -/
theorem paper_isMinimizer_image_div_iff (criterion : (ℕ → Vec n) → ℚ) (α : ℝ) (hα : α ≠ 0)
    (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) (grid : Finset ℝ) (lam : ℝ) :
    IsMinimizer (grid.image fun lam => lam / α)
        (fun μ => criterion (paperL2Params α 0 η G θ μ)) (lam / α) ↔
      IsMinimizer grid (fun lam => criterion (paperDecayParams α 0 η G θ lam)) lam := by
  rw [← mem_minimizerSet_coe_iff, ← mem_minimizerSet_coe_iff, Finset.coe_image]
  exact div_mem_paperL2Minimizers_iff criterion α hα η G θ ↑grid lam

/-! ## Momentum zero and multiplier one: the runs of `AdamW.SGDArgminTransport` -/

section MultiplierOne

variable {γ : Type*} [LE γ]

/-- At momentum zero and multiplier one, the L2 parameter trajectory of Algorithm 1 is the run
`l2Run` of `AdamW.SGDArgminTransport`, for every learning rate, coefficient, field and initial
parameter. -/
theorem paperL2Params_one_eq_l2Run (α μ : ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperL2Params α 0 (fun _ => 1) G θ μ = l2Run α μ G θ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' : (paperSGDRun α 0 μ (fun _ => 1) false G θ t).param = l2Run α μ G θ t := ih
    show (paperSGDRun α 0 μ (fun _ => 1) false G θ (t + 1)).param = l2Run α μ G θ (t + 1)
    rw [paperSGDRun_succ, l2Run_succ, ← ih']
    have h := paper_sgd_no_momentum α μ 1
      (paperSGDRun α 0 μ (fun _ => 1) false G θ t)
      (G t (paperSGDRun α 0 μ (fun _ => 1) false G θ t).param)
    simp only [one_mul] at h
    exact h

/-- At momentum zero and multiplier one, the decoupled parameter trajectory of Algorithm 1 is
the run `decayRun` of Eq. (1), for every learning rate, decay coefficient, field and initial
parameter. -/
theorem paperDecayParams_one_eq_decayRun (α lam : ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperDecayParams α 0 (fun _ => 1) G θ lam = decayRun α lam G θ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih =>
    have ih' : (paperSGDRun α 0 lam (fun _ => 1) true G θ t).param = decayRun α lam G θ t := ih
    show (paperSGDRun α 0 lam (fun _ => 1) true G θ (t + 1)).param =
      decayRun α lam G θ (t + 1)
    rw [paperSGDRun_succ, decayRun_succ, ← ih']
    have h := paper_sgdw_no_momentum α lam 1
      (paperSGDRun α 0 lam (fun _ => 1) true G θ t)
      (G t (paperSGDRun α 0 lam (fun _ => 1) true G θ t).param)
    simp only [one_mul] at h
    exact h

/-- At momentum zero and multiplier one, the L2 minimizer sets are the sets `l2Minimizers` of
`AdamW.SGDArgminTransport`, for every criterion and declared domain. -/
theorem paperL2Minimizers_one_eq (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (E : Set ℝ) :
    paperL2Minimizers criterion α 0 (fun _ => 1) G θ E = l2Minimizers criterion α G θ E := by
  unfold paperL2Minimizers l2Minimizers
  simp only [paperL2Params_one_eq_l2Run]

/-- At momentum zero and multiplier one, the decay minimizer sets are the sets
`decayMinimizers` of `AdamW.SGDArgminTransport`. -/
theorem paperDecayMinimizers_one_eq (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    paperDecayMinimizers criterion α 0 (fun _ => 1) G θ D =
      decayMinimizers criterion α G θ D := by
  unfold paperDecayMinimizers decayMinimizers
  simp only [paperDecayParams_one_eq_decayRun]

/-- The transport `l2Minimizers_image_div` of `AdamW.SGDArgminTransport` (one fixed learning
rate, no momentum) is the case of the multiplier one of `paperL2Minimizers_image_div`. -/
theorem l2Minimizers_image_div_at_multiplier_one (criterion : (ℕ → Vec n) → γ) (α : ℝ)
    (hα : α ≠ 0) (G : ℕ → Vec n → Vec n) (θ : Vec n) (D : Set ℝ) :
    l2Minimizers criterion α G θ ((fun lam => lam / α) '' D) =
      (fun lam => lam / α) '' decayMinimizers criterion α G θ D := by
  rw [← paperL2Minimizers_one_eq, ← paperDecayMinimizers_one_eq]
  exact paperL2Minimizers_image_div criterion α hα (fun _ => 1) G θ D

end MultiplierOne

end AdamW.SGDScheduledTransport
