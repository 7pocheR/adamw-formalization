import AdamW.Lua.SGDTransition

/-!
# Algorithm 1: L2 coefficients versus decoupled decay, with and without momentum

Source: arXiv:1711.05101v3, `iclr2019_crc.tex`. Algorithm 1 (TeX lines 266-283) states SGD
with L2 regularization and SGDW, both with a momentum factor and a schedule multiplier.
This module uses the existing run `paperSGDRun` and step `paperMomentumStep` unchanged. In
`paperSGDRun α β c η decoupled G θ` the second argument `β` is the momentum factor, `η t`
is the schedule multiplier at step `t`, `G` is the supplied field and `θ` the initial
parameter; the initial momentum is zero. The coefficient `c` is the L2 coefficient when
`decoupled = false` and the decay coefficient when `decoupled = true`.

All statements concern parameter trajectories, in exact real arithmetic:
* `zero_momentum_param_run_eq`: with zero momentum and any common schedule, the L2 run with
  coefficient `μ` and the decoupled run with coefficient `lam` have equal parameters at
  every step whenever `α * μ = lam`;
* `first_step_param_eq`, `second_step_param_sub`: with any momentum factor and
  `α * μ = lam`, the first update agrees for every initial parameter and supplied field,
  and the second-step parameters differ by exactly `-(β * (η 0 * lam)) * θ i`;
* `no_universal_l2_coefficient`: for positive dimension, `β ≠ 0` and `η 0 * lam ≠ 0`, no
  single L2 coefficient makes every parameter trajectory equal to the decoupled one, for
  every learning rate `α` including `0`;
* `no_universal_l2_coefficient_of_zero_rate`: for `α = 0` and `η 0 * lam ≠ 0` no L2
  coefficient does so for any momentum factor;
* `universal_l2_coefficient_iff`: for a constant multiplier `η` such a coefficient exists
  exactly when `n = 0 ∨ η * lam = 0 ∨ (β = 0 ∧ α ≠ 0)`.
These are statements about a correspondence valid for all initial parameters and fields.
Particular runs can still agree (`zero_start_runs_agree`), and correspondences other than a
single constant L2 coefficient are not addressed. No statement concerns floating-point
execution, the released code or historical training settings.
-/

noncomputable section

namespace AdamW.SGDMomentumLimit

variable {n : ℕ}

/-- The zero supplied field. -/
def zeroField : ℕ → Vec n → Vec n := fun _ _ _ => 0

/-! ## Unfolding the existing run and step -/

theorem run_zero (α β c : ℝ) (η : ℕ → ℝ) (d : Bool) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperSGDRun α β c η d G θ 0 = ⟨θ, fun _ => 0⟩ :=
  rfl

theorem run_one (α β c : ℝ) (η : ℕ → ℝ) (d : Bool) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperSGDRun α β c η d G θ 1 = paperMomentumStep α β c (η 0) d ⟨θ, fun _ => 0⟩ (G 0 θ) :=
  rfl

theorem run_two (α β c : ℝ) (η : ℕ → ℝ) (d : Bool) (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    paperSGDRun α β c η d G θ 2 =
      paperMomentumStep α β c (η 1) d (paperSGDRun α β c η d G θ 1)
        (G 1 (paperSGDRun α β c η d G θ 1).param) :=
  rfl

theorem l2Step_param (α β μ η : ℝ) (s : MomentumState n) (g : Vec n) (i : Fin n) :
    (paperMomentumStep α β μ η false s g).param i =
      s.param i - (β * s.momentum i + η * α * (g i + μ * s.param i)) := by
  simp only [paperMomentumStep, Bool.false_eq_true, ↓reduceIte, sub_zero]

theorem l2Step_momentum (α β μ η : ℝ) (s : MomentumState n) (g : Vec n) (i : Fin n) :
    (paperMomentumStep α β μ η false s g).momentum i =
      β * s.momentum i + η * α * (g i + μ * s.param i) := by
  simp only [paperMomentumStep, Bool.false_eq_true, ↓reduceIte]

theorem wdStep_param (α β lam η : ℝ) (s : MomentumState n) (g : Vec n) (i : Fin n) :
    (paperMomentumStep α β lam η true s g).param i =
      s.param i - (β * s.momentum i + η * α * g i) - η * lam * s.param i := by
  simp only [paperMomentumStep, ↓reduceIte]

theorem wdStep_momentum (α β lam η : ℝ) (s : MomentumState n) (g : Vec n) (i : Fin n) :
    (paperMomentumStep α β lam η true s g).momentum i = β * s.momentum i + η * α * g i := by
  simp only [paperMomentumStep, ↓reduceIte]

/-! ## Zero supplied field: the first two parameters in closed form -/

theorem l2_zeroField_one (α β μ : ℝ) (η : ℕ → ℝ) (θ : Vec n) (i : Fin n) :
    (paperSGDRun α β μ η false zeroField θ 1).param i = (1 - η 0 * α * μ) * θ i := by
  rw [run_one]
  simp only [l2Step_param, zeroField]
  ring

theorem wd_zeroField_one (α β lam : ℝ) (η : ℕ → ℝ) (θ : Vec n) (i : Fin n) :
    (paperSGDRun α β lam η true zeroField θ 1).param i = (1 - η 0 * lam) * θ i := by
  rw [run_one]
  simp only [wdStep_param, zeroField]
  ring

theorem l2_zeroField_two (α β μ : ℝ) (η : ℕ → ℝ) (θ : Vec n) (i : Fin n) :
    (paperSGDRun α β μ η false zeroField θ 2).param i =
      ((1 - η 1 * α * μ) * (1 - η 0 * α * μ) - β * (η 0 * α * μ)) * θ i := by
  rw [run_two, run_one]
  simp only [l2Step_param, l2Step_momentum, zeroField]
  ring

theorem wd_zeroField_two (α β lam : ℝ) (η : ℕ → ℝ) (θ : Vec n) (i : Fin n) :
    (paperSGDRun α β lam η true zeroField θ 2).param i =
      (1 - η 1 * lam) * (1 - η 0 * lam) * θ i := by
  rw [run_two, run_one]
  simp only [wdStep_param, wdStep_momentum, zeroField]
  ring

/-! ## Zero momentum: any common schedule preserves the parameter run -/

/-- Algorithm 1 at momentum zero with an arbitrary common schedule: the L2 run with
coefficient `μ` and the decoupled run with coefficient `lam` have equal parameter
trajectories whenever `α * μ = lam`. -/
theorem zero_momentum_param_run_eq (α μ lam : ℝ) (η : ℕ → ℝ) (h : α * μ = lam)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    (paperSGDRun α 0 μ η false G θ t).param = (paperSGDRun α 0 lam η true G θ t).param := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hL := paper_sgd_no_momentum α μ (η t) (paperSGDRun α 0 μ η false G θ t)
      (G t (paperSGDRun α 0 μ η false G θ t).param)
    have hW := paper_sgdw_no_momentum α lam (η t) (paperSGDRun α 0 lam η true G θ t)
      (G t (paperSGDRun α 0 lam η true G θ t).param)
    rw [paperSGDRun_succ, paperSGDRun_succ]
    refine hL.trans (Eq.trans ?_ hW.symm)
    rw [ih]
    exact sgd_equiv_of_scale (η t * α) μ (η t * lam) (by rw [mul_assoc, h]) _ _

/-- The same with the coefficient `lam / α`, for `α ≠ 0`. -/
theorem zero_momentum_param_run_eq_div (α lam : ℝ) (hα : α ≠ 0) (η : ℕ → ℝ)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    (paperSGDRun α 0 (lam / α) η false G θ t).param =
      (paperSGDRun α 0 lam η true G θ t).param :=
  zero_momentum_param_run_eq α (lam / α) lam η (mul_div_cancel₀ lam hα) G θ t

/-! ## With momentum: agreement at the first step, exact discrepancy at the second -/

/-- With any momentum factor, `α * μ = lam` makes the first update agree for every initial
parameter and supplied field, because the initial momentum is zero. -/
theorem first_step_param_eq (α β μ lam : ℝ) (η : ℕ → ℝ) (h : α * μ = lam)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) :
    (paperSGDRun α β μ η false G θ 1).param = (paperSGDRun α β lam η true G θ 1).param := by
  subst h
  funext i
  simp only [run_one, l2Step_param, wdStep_param]
  ring

/-- With `α * μ = lam`, the second-step parameters differ by exactly
`-(β * (η 0 * lam)) * θ i`, for every initial parameter and supplied field. -/
theorem second_step_param_sub (α β μ lam : ℝ) (η : ℕ → ℝ) (h : α * μ = lam)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (i : Fin n) :
    (paperSGDRun α β μ η false G θ 2).param i - (paperSGDRun α β lam η true G θ 2).param i =
      -(β * (η 0 * lam) * θ i) := by
  have h1 := first_step_param_eq α β μ lam η h G θ
  subst h
  rw [run_two, run_two, l2Step_param, wdStep_param, ← h1]
  simp only [run_one, l2Step_momentum, wdStep_momentum]
  ring

/-! ## The universal correspondence fails with momentum -/

/-- For positive dimension, nonzero momentum factor and `η 0 * lam ≠ 0`, no single L2
coefficient makes the parameter trajectories equal to the decoupled ones for every initial
parameter and supplied field. The learning rate `α` is arbitrary, including `0`. The
witness run starts at the constant parameter one with the zero field; the first update
forces `α * μ = lam` and the second then forces `β * (η 0 * lam) = 0`. -/
theorem no_universal_l2_coefficient (hn : 0 < n) (α β lam : ℝ) (η : ℕ → ℝ)
    (hβ : β ≠ 0) (hηlam : η 0 * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec n) (G : ℕ → Vec n → Vec n) (t : ℕ),
      (paperSGDRun α β μ η false G θ t).param = (paperSGDRun α β lam η true G θ t).param := by
  rintro ⟨μ, h⟩
  have h1 : (1 - η 0 * α * μ) * 1 = (1 - η 0 * lam) * 1 := by
    have h1' := congrFun (h (fun _ => 1) zeroField 1) ⟨0, hn⟩
    rwa [l2_zeroField_one, wd_zeroField_one] at h1'
  have h2 : ((1 - η 1 * α * μ) * (1 - η 0 * α * μ) - β * (η 0 * α * μ)) * 1 =
      (1 - η 1 * lam) * (1 - η 0 * lam) * 1 := by
    have h2' := congrFun (h (fun _ => 1) zeroField 2) ⟨0, hn⟩
    rwa [l2_zeroField_two, wd_zeroField_two] at h2'
  have hη0 : η 0 ≠ 0 := left_ne_zero_of_mul hηlam
  have hαμ : α * μ = lam := by
    apply mul_left_cancel₀ hη0
    linear_combination -h1
  have hzero : β * (η 0 * lam) = 0 := by
    linear_combination -h2 + (η 0 * η 1 * (α * μ + lam) - η 0 - η 1 - β * η 0) * hαμ
  exact mul_ne_zero hβ hηlam hzero

/-- The same statement for a constant multiplier `η`. -/
theorem no_universal_l2_coefficient_const (hn : 0 < n) (α β lam η : ℝ)
    (hβ : β ≠ 0) (hηlam : η * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec n) (G : ℕ → Vec n → Vec n) (t : ℕ),
      (paperSGDRun α β μ (fun _ => η) false G θ t).param =
        (paperSGDRun α β lam (fun _ => η) true G θ t).param :=
  no_universal_l2_coefficient hn α β lam (fun _ => η) hβ hηlam

/-- At learning rate zero the L2 run does not move while the decoupled run decays, so no
coefficient works for any momentum factor once `η 0 * lam ≠ 0`. -/
theorem no_universal_l2_coefficient_of_zero_rate (hn : 0 < n) (β lam : ℝ) (η : ℕ → ℝ)
    (hηlam : η 0 * lam ≠ 0) :
    ¬ ∃ μ : ℝ, ∀ (θ : Vec n) (G : ℕ → Vec n → Vec n) (t : ℕ),
      (paperSGDRun 0 β μ η false G θ t).param = (paperSGDRun 0 β lam η true G θ t).param := by
  rintro ⟨μ, h⟩
  have h1 : (1 - η 0 * 0 * μ) * 1 = (1 - η 0 * lam) * 1 := by
    have h1' := congrFun (h (fun _ => 1) zeroField 1) ⟨0, hn⟩
    rwa [l2_zeroField_one, wd_zeroField_one] at h1'
  exact hηlam (by linear_combination h1)

/-! ## Degenerate cases and the exact condition for a constant multiplier -/

theorem momentumState_ext {s r : MomentumState n} (hp : s.param = r.param)
    (hm : s.momentum = r.momentum) : s = r := by
  cases s
  cases r
  cases hp
  cases hm
  rfl

/-- With coefficient zero the L2 step and the decoupled step coincide as states. -/
theorem step_zero_coefficient (α β η : ℝ) (s : MomentumState n) (g : Vec n) :
    paperMomentumStep α β 0 η false s g = paperMomentumStep α β 0 η true s g := by
  apply momentumState_ext
  · funext i
    rw [l2Step_param, wdStep_param]
    ring
  · funext i
    rw [l2Step_momentum, wdStep_momentum]
    ring

theorem run_zero_coefficient (α β : ℝ) (η : ℕ → ℝ) (G : ℕ → Vec n → Vec n) (θ : Vec n)
    (t : ℕ) : paperSGDRun α β 0 η false G θ t = paperSGDRun α β 0 η true G θ t := by
  unfold paperSGDRun
  apply trajectory_congr
  intro k p
  exact step_zero_coefficient α β (η k) p (G k p.param)

/-- A zero schedule leaves both runs at the initial parameter with zero momentum. -/
theorem run_of_zero_multiplier (α β c : ℝ) (η : ℕ → ℝ) (hη : ∀ t, η t = 0) (d : Bool)
    (G : ℕ → Vec n → Vec n) (θ : Vec n) (t : ℕ) :
    (∀ i, (paperSGDRun α β c η d G θ t).param i = θ i) ∧
      ∀ i, (paperSGDRun α β c η d G θ t).momentum i = 0 := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨hp, hm⟩ := ih
    rw [paperSGDRun_succ]
    cases d with
    | false =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [l2Step_param, hp i, hm i, hη t]
        ring
      · rw [l2Step_momentum, hm i, hη t]
        ring
    | true =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [wdStep_param, hp i, hm i, hη t]
        ring
      · rw [wdStep_momentum, hm i, hη t]
        ring

/-- From the zero parameter with the zero field both runs stay at zero, for every momentum
factor, schedule and coefficient. -/
theorem zero_start_zeroField (α β c : ℝ) (η : ℕ → ℝ) (d : Bool) (t : ℕ) :
    (∀ i, (paperSGDRun α β c η d zeroField (0 : Vec n) t).param i = 0) ∧
      ∀ i, (paperSGDRun α β c η d zeroField (0 : Vec n) t).momentum i = 0 := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ t ih =>
    obtain ⟨hp, hm⟩ := ih
    rw [paperSGDRun_succ]
    cases d with
    | false =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [l2Step_param, hp i, hm i]
        simp only [zeroField]
        ring
      · rw [l2Step_momentum, hp i, hm i]
        simp only [zeroField]
        ring
    | true =>
      refine ⟨fun i => ?_, fun i => ?_⟩
      · rw [wdStep_param, hp i, hm i]
        simp only [zeroField]
        ring
      · rw [wdStep_momentum, hm i]
        simp only [zeroField]
        ring

/-- Particular runs can agree for every coefficient: the failure of the universal
correspondence is not a statement that all runs differ. -/
theorem zero_start_runs_agree (α β μ lam : ℝ) (η : ℕ → ℝ) (t : ℕ) :
    (paperSGDRun α β μ η false zeroField (0 : Vec n) t).param =
      (paperSGDRun α β lam η true zeroField (0 : Vec n) t).param :=
  funext fun i => ((zero_start_zeroField α β μ η false t).1 i).trans
    ((zero_start_zeroField α β lam η true t).1 i).symm

/-- For a constant multiplier `η`, a single L2 coefficient reproducing every decoupled
parameter trajectory exists exactly in the degenerate dimension, when `η * lam = 0`, or
at zero momentum with nonzero learning rate. -/
theorem universal_l2_coefficient_iff (α β lam η : ℝ) :
    (∃ μ : ℝ, ∀ (θ : Vec n) (G : ℕ → Vec n → Vec n) (t : ℕ),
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
      exact no_universal_l2_coefficient_of_zero_rate hn' β lam (fun _ => η) hηlam ⟨μ, hμ⟩
    · exact no_universal_l2_coefficient hn' α β lam (fun _ => η) hβ hηlam ⟨μ, hμ⟩
  · rintro (hn | hηlam | ⟨hβ, hα⟩)
    · subst hn
      exact ⟨0, fun _ _ _ => funext fun i => Fin.elim0 i⟩
    · rcases mul_eq_zero.mp hηlam with hη | hlam
      · refine ⟨0, fun θ G t => funext fun i => ?_⟩
        rw [(run_of_zero_multiplier α β 0 (fun _ => η) (fun _ => hη) false G θ t).1 i,
          (run_of_zero_multiplier α β lam (fun _ => η) (fun _ => hη) true G θ t).1 i]
      · refine ⟨0, fun θ G t => ?_⟩
        rw [hlam, run_zero_coefficient]
    · subst hβ
      exact ⟨lam / α, fun θ G t => zero_momentum_param_run_eq_div α lam hα (fun _ => η) G θ t⟩

end AdamW.SGDMomentumLimit
