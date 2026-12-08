import AdamW.Algebra
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

noncomputable section

namespace AdamW

variable {n : ℕ}

structure AdamConfig where
  learningRate : ℝ
  beta1 : ℝ
  beta2 : ℝ
  epsilon : ℝ
  regularization : ℝ

structure AdamState (n : ℕ) where
  step : ℕ
  param : Vec n
  firstMoment : Vec n
  secondMoment : Vec n

def initialAdamState (θ : Vec n) : AdamState n :=
  ⟨0, θ, fun _ => 0, fun _ => 0⟩

def firstMomentUpdate (β : ℝ) (m g : Vec n) : Vec n :=
  fun i => β * m i + (1 - β) * g i

def secondMomentUpdate (β : ℝ) (v g : Vec n) : Vec n :=
  fun i => β * v i + (1 - β) * g i ^ 2

def biasCorrect (β : ℝ) (t : ℕ) (m : Vec n) : Vec n :=
  fun i => m i / (1 - β ^ t)

/-- Algorithm 2's parameter update, after bias correction. -/
def adamDirection (c : AdamConfig) (t : ℕ) (m v : Vec n) : Vec n :=
  fun i => c.learningRate * biasCorrect c.beta1 t m i /
    (Real.sqrt (biasCorrect c.beta2 t v i) + c.epsilon)

def adamStep (c : AdamConfig) (η : ℝ) (decoupled : Bool)
    (s : AdamState n) (g : Vec n) : AdamState n :=
  let u := if decoupled then g else fun i => g i + c.regularization * s.param i
  let m := firstMomentUpdate c.beta1 s.firstMoment u
  let v := secondMomentUpdate c.beta2 s.secondMoment u
  let d := adamDirection c (s.step + 1) m v
  ⟨s.step + 1,
    (fun i => s.param i - η * (d i +
      if decoupled then c.regularization * s.param i else 0)), m, v⟩

def adamL2Step (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) :=
  adamStep c η false s g

def adamWStep (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) :=
  adamStep c η true s g

theorem adamW_firstMoment (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) :
    (adamWStep c η s g).firstMoment = firstMomentUpdate c.beta1 s.firstMoment g := rfl

theorem adamW_secondMoment (c : AdamConfig) (η : ℝ) (s : AdamState n) (g : Vec n) :
    (adamWStep c η s g).secondMoment = secondMomentUpdate c.beta2 s.secondMoment g := rfl

theorem adamW_moments_independent_of_decay (c : AdamConfig) (lam η : ℝ)
    (s : AdamState n) (g : Vec n) :
    (adamWStep {c with regularization := lam} η s g).firstMoment =
      (adamWStep c η s g).firstMoment ∧
    (adamWStep {c with regularization := lam} η s g).secondMoment =
      (adamWStep c η s g).secondMoment := ⟨rfl, rfl⟩

theorem adam_zero_decay_coincides (c : AdamConfig) (hlam : c.regularization = 0)
    (η : ℝ) (s : AdamState n) (g : Vec n) :
    adamL2Step c η s g = adamWStep c η s g := by
  simp [adamL2Step, adamWStep, adamStep, hlam]

theorem secondMomentUpdate_nonneg (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (v g : Vec n) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ secondMomentUpdate β v g i := by
  intro i
  exact add_nonneg (mul_nonneg hβ0 (hv i))
    (mul_nonneg (sub_nonneg.mpr hβ1) (sq_nonneg (g i)))

theorem bias_denominator_pos (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (t : ℕ) :
    0 < 1 - β ^ (t + 1) := by
  have hp : β ^ (t + 1) < 1 := pow_lt_one₀ hβ0 hβ1 (by omega)
  linarith

theorem adam_denominator_pos (c : AdamConfig) (hε : 0 < c.epsilon)
    (t : ℕ) (v : Vec n) (i : Fin n) :
    0 < Real.sqrt (biasCorrect c.beta2 t v i) + c.epsilon :=
  add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) hε

theorem adamStep_secondMoment_nonneg (c : AdamConfig)
    (hβ0 : 0 ≤ c.beta2) (hβ1 : c.beta2 ≤ 1) (η : ℝ) (decoupled : Bool)
    (s : AdamState n) (g : Vec n) (hv : ∀ i, 0 ≤ s.secondMoment i) :
    ∀ i, 0 ≤ (adamStep c η decoupled s g).secondMoment i := by
  apply secondMomentUpdate_nonneg c.beta2 hβ0 hβ1 _ _ hv

/-- The released Adam arithmetic, over real numbers. The old step is used in
learning-rate decay. Its epsilon is outside the uncorrected square root. -/
def sourceAdamDirection (c : AdamConfig) (learningRateDecay : ℝ)
    (oldStep : ℕ) (m v : Vec n) : Vec n :=
  let clr := c.learningRate / (1 + (oldStep : ℝ) * learningRateDecay)
  let a := 1 - c.beta1 ^ (oldStep + 1)
  let b := 1 - c.beta2 ^ (oldStep + 1)
  fun i => (clr * Real.sqrt b / a) * m i / (Real.sqrt (v i) + c.epsilon)

def sourceAdamStep (c : AdamConfig) (learningRateDecay decayCurrent : ℝ)
    (decoupled : Bool) (s : AdamState n) (g : Vec n) : AdamState n :=
  let u := if decoupled then g else fun i => g i + c.regularization * s.param i
  let m := firstMomentUpdate c.beta1 s.firstMoment u
  let v := secondMomentUpdate c.beta2 s.secondMoment u
  let d := sourceAdamDirection c learningRateDecay s.step m v
  ⟨s.step + 1,
    (fun i => (s.param i - d i) - if decoupled then decayCurrent * s.param i else 0),
    m, v⟩

/-- The source direction can be expressed using bias-corrected moments
by replacing epsilon with `ε / Real.sqrt b`, under the hypotheses below.
This identity does not characterize when updates coincide. -/
theorem source_direction_as_corrected (lr a b m v ε : ℝ)
    (ha : a ≠ 0) (hb : 0 < b) (hv : 0 ≤ v) :
    (lr * Real.sqrt b / a) * m / (Real.sqrt v + ε) =
      lr * (m / a) / (Real.sqrt (v / b) + ε / Real.sqrt b) := by
  have hs : Real.sqrt b ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hb)
  rw [Real.sqrt_div hv]
  field_simp

structure MomentumState (n : ℕ) where
  param : Vec n
  momentum : Vec n

def paperMomentumStep (α β lam η : ℝ) (decoupled : Bool)
    (s : MomentumState n) (g : Vec n) : MomentumState n :=
  let u := if decoupled then g else fun i => g i + lam * s.param i
  let m := fun i => β * s.momentum i + η * α * u i
  ⟨fun i => s.param i - m i - (if decoupled then η * lam * s.param i else 0), m⟩

def paperSGDStep (α β lam η : ℝ) := @paperMomentumStep n α β lam η false
def paperSGDWStep (α β lam η : ℝ) := @paperMomentumStep n α β lam η true

theorem paper_sgd_no_momentum (α lam η : ℝ) (s : MomentumState n) (g : Vec n) :
    (paperSGDStep α 0 lam η s g).param = sgdL2 (η * α) lam s.param g := by
  funext i
  simp [paperSGDStep, paperMomentumStep, sgdL2]

theorem paper_sgdw_no_momentum (α lam η : ℝ) (s : MomentumState n) (g : Vec n) :
    (paperSGDWStep α 0 lam η s g).param = sgdWD (η * α) (η * lam) s.param g := by
  funext i
  simp only [paperSGDWStep, paperMomentumStep, ↓reduceIte,
    zero_mul, zero_add, sgdWD]
  ring

def cosineMultiplier (phase : ℝ) : ℝ := (1 + Real.cos (Real.pi * phase)) / 2

theorem cosineMultiplier_zero : cosineMultiplier 0 = 1 := by
  norm_num [cosineMultiplier]

theorem cosineMultiplier_one : cosineMultiplier 1 = 0 := by
  simp [cosineMultiplier]

theorem cosineMultiplier_bounds (phase : ℝ) :
    0 ≤ cosineMultiplier phase ∧ cosineMultiplier phase ≤ 1 := by
  have hl := Real.neg_one_le_cos (Real.pi * phase)
  have hu := Real.cos_le_one (Real.pi * phase)
  constructor <;> dsimp [cosineMultiplier] <;> linarith

def normalizedDecay (lamnorm batchSize trainingCount epochs : ℝ) : ℝ :=
  lamnorm * Real.sqrt (batchSize / (trainingCount * epochs))

def sourceNormalizedDecay (lamnorm batches epochs : ℝ) : ℝ :=
  lamnorm / Real.sqrt (batches * epochs)

structure ScheduleState where
  phase : ℝ
  epochsInCycle : ℝ
  nextRestartEpoch : ℝ

/-- Literal real interpretation of learningRateCosineSGDR when LRdec is true. -/
noncomputable def sourceScheduleStep (epoch batches cycleMultiplier : ℝ)
    (s : ScheduleState) : ScheduleState :=
  let advanced := min (s.phase + 1 / (s.epochsInCycle * batches)) 1
  if advanced ≥ 1 ∧ epoch = s.nextRestartEpoch then
    ⟨0, s.epochsInCycle * cycleMultiplier,
      s.nextRestartEpoch + s.epochsInCycle * cycleMultiplier⟩
  else ⟨advanced, s.epochsInCycle, s.nextRestartEpoch⟩

/-- Identity model for optimizer state between scheduler execution and the
optimizer call. This is not a theorem about the released training driver. -/
def restartAdam (s : AdamState n) : AdamState n := s

theorem restart_preserves_state (s : AdamState n) : restartAdam s = s := rfl

/-- A reachable first-step separation of the actual Adam and AdamW recurrences,
using beta1 = beta2 = 0 and positive learning rate, epsilon, and decay. -/
theorem adam_first_step_separation :
    (adamL2Step ⟨1, 0, 0, 1, 1⟩ 1
      (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param ≠
    (adamWStep ⟨1, 0, 0, 1, 1⟩ 1
      (initialAdamState (fun _ : Fin 1 => 1)) (fun _ => 0)).param := by
  intro h
  have hi := congrFun h 0
  norm_num [adamL2Step, adamWStep, adamStep, initialAdamState, firstMomentUpdate,
    secondMomentUpdate, adamDirection, biasCorrect] at hi

end AdamW
