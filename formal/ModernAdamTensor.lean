import NN.Runtime.Optim.Optimizers
import NN.Spec.Core.Context.Real
import AdamW.Optimizer

/-!
Exact-real correspondence for the pinned TorchLean Adam and AdamW tensor updates.
Coordinates are flattened by the existing row-major `Shape.Coord` equivalence.
The supplied update tensor is not identified with a derivative. This file makes
no assertion about native arithmetic or a Python implementation.
-/

noncomputable section

namespace ModernAdamTensor

open Spec TorchLean TorchLean.Tensor

abbrev Weight (shape : Shape) := Tensor ℝ shape
abbrev Flat (shape : Shape) := AdamW.Vec (Shape.size shape)
abbrev AdamState (shape : Shape) := Optim.Adam.State ℝ shape
abbrev AdamWState (shape : Shape) := Optim.AdamW.State ℝ shape

/-- Row-major coordinate projection, valid also for scalar and zero-size shapes. -/
def toVec {shape : Shape} (w : Weight shape) : Flat shape :=
  fun i => w (Shape.Coord.unlinearize i)

/-- Row-major reconstruction uses the same pinned tensor representation. -/
def fromVec {shape : Shape} (w : Flat shape) : Weight shape :=
  TorchLean.Tensor.Internal.Rep.ofFn (fun coordinate =>
    w (Shape.Coord.linearize coordinate))

@[simp] theorem toVec_fromVec {shape : Shape} (w : Flat shape) :
    toVec (fromVec w) = w := by
  funext i
  simp [toVec, fromVec]

@[simp] theorem fromVec_toVec {shape : Shape} (w : Weight shape) :
    fromVec (toVec w) = w := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro coordinate
  simp [fromVec, toVec]

@[simp] theorem toVec_full {shape : Shape} (a : ℝ) (i : Fin (Shape.size shape)) :
    toVec (Tensor.full shape a) i = a := by
  simp [toVec]

@[simp] theorem toVec_add {shape : Shape} (a b : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (addSpec a b) i = toVec a i + toVec b i := by
  simp [toVec, addSpec]

@[simp] theorem toVec_sub {shape : Shape} (a b : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (subSpec a b) i = toVec a i - toVec b i := by
  simp [toVec, subSpec]

@[simp] theorem toVec_mul {shape : Shape} (a b : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (mulSpec a b) i = toVec a i * toVec b i := by
  simp [toVec, mulSpec]

@[simp] theorem toVec_div {shape : Shape} (a b : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (divSpec a b) i = toVec a i / toVec b i := by
  simp [toVec, divSpec]

/-- Tensor scaling multiplies on the right, as in the pinned implementation. -/
@[simp] theorem toVec_scale {shape : Shape} (a : Weight shape) (c : ℝ)
    (i : Fin (Shape.size shape)) :
    toVec (scaleSpec a c) i = toVec a i * c := by
  simp [toVec, scaleSpec, TorchLean.Tensor.map]

@[simp] theorem toVec_square {shape : Shape} (a : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (squareSpec a) i = (toVec a i) ^ 2 := by
  simp [toVec, squareSpec, TorchLean.Tensor.map, pow_two]

private theorem sqrt_max_zero (x : ℝ) : Real.sqrt (max x 0) = Real.sqrt x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h]
  · have hn : x ≤ 0 := le_of_not_ge h
    simp [max_eq_right hn, Real.sqrt_eq_zero_of_nonpos hn]

@[simp] theorem toVec_sqrt {shape : Shape} (a : Weight shape)
    (i : Fin (Shape.size shape)) :
    toVec (sqrtSpec a) i = Real.sqrt (toVec a i) := by
  simp only [toVec, sqrtSpec, TorchLean.Tensor.map,
    TorchLean.Tensor.Internal.Rep.map_apply]
  change Real.sqrt (max (a (Shape.Coord.unlinearize i)) 0) =
    Real.sqrt (a (Shape.Coord.unlinearize i))
  exact sqrt_max_zero _

@[simp] theorem toVec_adaptive {shape : Shape} (lr epsilon : ℝ)
    (v : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (Optim.adaptiveLearningRate lr epsilon v) i =
      lr / (Real.sqrt (toVec v i) + epsilon) := by
  classical
  simp only [Optim.adaptiveLearningRate, toVec_div, toVec_add,
    toVec_full, toVec_sqrt]

/-- Cached real powers agree with natural powers, including at step zero. -/
@[simp] theorem scalarPowNat_real (x : ℝ) (t : ℕ) :
    Optim.scalarPowNat x t = x ^ t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Optim.scalarPowNat, ih, pow_succ]

/-- The projection includes all fields present in the paper state. -/
def toPaperAdam {shape : Shape} (s : AdamState shape) (p : Weight shape) :
    AdamW.AdamState (Shape.size shape) :=
  ⟨s.stepCount, toVec p, toVec s.firstMoment, toVec s.secondMoment⟩

def toPaperAdamW {shape : Shape} (s : AdamWState shape) (p : Weight shape) :
    AdamW.AdamState (Shape.size shape) :=
  ⟨s.stepCount, toVec p, toVec s.firstMoment, toVec s.secondMoment⟩

private theorem paperState_ext {n : ℕ} (a b : AdamW.AdamState n)
    (ht : a.step = b.step) (hp : a.param = b.param)
    (hm : a.firstMoment = b.firstMoment) (hv : a.secondMoment = b.secondMoment) :
    a = b := by
  cases a
  cases b
  simp_all

theorem adam_init_toPaper {shape : Shape} (lr b1 b2 epsilon : ℝ)
    (p : Weight shape) :
    toPaperAdam (Optim.Adam.init lr b1 b2 epsilon p) p =
      AdamW.initialAdamState (toVec p) := by
  apply paperState_ext
  · rfl
  · rfl
  · funext i; exact toVec_full 0 i
  · funext i; exact toVec_full 0 i

theorem adamW_init_toPaper {shape : Shape} (lr wd b1 b2 epsilon : ℝ)
    (p : Weight shape) :
    toPaperAdamW (Optim.AdamW.init lr wd b1 b2 epsilon p) p =
      AdamW.initialAdamState (toVec p) := by
  apply paperState_ext
  · rfl
  · rfl
  · funext i; exact toVec_full 0 i
  · funext i; exact toVec_full 0 i

theorem adam_update_firstMoment {shape : Shape} (s : AdamState shape)
    (p u : Weight shape) :
    toVec (Optim.Adam.update s p u).optimizerState.firstMoment =
      AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec u) := by
  classical
  funext i
  change toVec (addSpec (scaleSpec s.firstMoment s.beta1)
    (scaleSpec u (1 - s.beta1))) i = _
  simp only [toVec_add, toVec_scale, AdamW.firstMomentUpdate]
  ring

theorem adam_update_secondMoment {shape : Shape} (s : AdamState shape)
    (p u : Weight shape) :
    toVec (Optim.Adam.update s p u).optimizerState.secondMoment =
      AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec u) := by
  classical
  funext i
  change toVec (addSpec (scaleSpec s.secondMoment s.beta2)
    (scaleSpec (squareSpec u) (1 - s.beta2))) i = _
  simp only [toVec_add, toVec_scale, toVec_square, AdamW.secondMomentUpdate]
  ring

theorem adam_corrected_firstMoment {shape : Shape} (s : AdamState shape)
    (p u : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (scaleSpec (Optim.Adam.update s p u).optimizerState.firstMoment
      (1 / (1 - s.powers.advance.first))) i =
      AdamW.biasCorrect s.beta1 (s.stepCount + 1)
        (AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec u)) i := by
  classical
  rw [toVec_scale, adam_update_firstMoment]
  simp only [Optim.AdamPowers.first_eq, scalarPowNat_real, AdamW.biasCorrect,
    div_eq_mul_inv, one_mul]

theorem adam_corrected_secondMoment {shape : Shape} (s : AdamState shape)
    (p u : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (scaleSpec (Optim.Adam.update s p u).optimizerState.secondMoment
      (1 / (1 - s.powers.advance.second))) i =
      AdamW.biasCorrect s.beta2 (s.stepCount + 1)
        (AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec u)) i := by
  classical
  rw [toVec_scale, adam_update_secondMoment]
  simp only [Optim.AdamPowers.second_eq, scalarPowNat_real, AdamW.biasCorrect,
    div_eq_mul_inv, one_mul]

theorem adam_update_parameter {shape : Shape} (s : AdamState shape)
    (p u : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (Optim.Adam.update s p u).parameters i =
      toVec p i -
        (s.learningRate /
          (Real.sqrt (AdamW.biasCorrect s.beta2 (s.stepCount + 1)
            (AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec u)) i)
              + s.epsilon)) *
        AdamW.biasCorrect s.beta1 (s.stepCount + 1)
          (AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec u)) i := by
  classical
  change toVec (subSpec p (mulSpec
    (Optim.adaptiveLearningRate s.learningRate s.epsilon
      (scaleSpec (Optim.Adam.update s p u).optimizerState.secondMoment
        (1 / (1 - s.powers.advance.second))))
    (scaleSpec (Optim.Adam.update s p u).optimizerState.firstMoment
      (1 / (1 - s.powers.advance.first))))) i = _
  rw [toVec_sub, toVec_mul, toVec_adaptive,
    adam_corrected_secondMoment, adam_corrected_firstMoment]

/-- The actual Adam call receives coupled L2 in its gradient argument. -/
def coupledInput {shape : Shape} (g p : Weight shape) (lam : ℝ) : Weight shape :=
  addSpec g (scaleSpec p lam)

theorem coupledInput_toVec {shape : Shape} (g p : Weight shape) (lam : ℝ) :
    toVec (coupledInput g p lam) =
      (fun i => toVec g i + lam * toVec p i) := by
  funext i
  simp only [coupledInput, toVec_add, toVec_scale]
  ring

/-- Coupled L2: full paper-state correspondence from an actual Adam update. -/
theorem adamL2_toPaper {shape : Shape} (c : AdamW.AdamConfig) (eta lam : ℝ)
    (s : AdamState shape) (p g : Weight shape)
    (hb1 : s.beta1 = c.beta1) (hb2 : s.beta2 = c.beta2)
    (hepsilon : s.epsilon = c.epsilon)
    (hlr : s.learningRate = eta * c.learningRate)
    (hlam : lam = c.regularization) :
    toPaperAdam (Optim.Adam.update s p (coupledInput g p lam)).optimizerState
        (Optim.Adam.update s p (coupledInput g p lam)).parameters =
      AdamW.adamL2Step c eta (toPaperAdam s p) (toVec g) := by
  classical
  let u := coupledInput g p lam
  have hu : toVec u = fun i => toVec g i + c.regularization * toVec p i := by
    rw [show u = coupledInput g p lam from rfl, coupledInput_toVec, hlam]
  apply paperState_ext
  · rfl
  · funext i
    change toVec (Optim.Adam.update s p u).parameters i =
      toVec p i - eta *
        (c.learningRate *
          AdamW.biasCorrect c.beta1 (s.stepCount + 1)
            (AdamW.firstMomentUpdate c.beta1 (toVec s.firstMoment)
              (fun j => toVec g j + c.regularization * toVec p j)) i /
          (Real.sqrt (AdamW.biasCorrect c.beta2 (s.stepCount + 1)
            (AdamW.secondMomentUpdate c.beta2 (toVec s.secondMoment)
              (fun j => toVec g j + c.regularization * toVec p j)) i)
              + c.epsilon) + 0)
    rw [adam_update_parameter, hu, hb1, hb2, hepsilon, hlr]
    simp only [div_eq_mul_inv]
    ring
  · change toVec (Optim.Adam.update s p u).optimizerState.firstMoment =
      AdamW.firstMomentUpdate c.beta1 (toVec s.firstMoment)
        (fun i => toVec g i + c.regularization * toVec p i)
    rw [adam_update_firstMoment, hu, hb1]
  · change toVec (Optim.Adam.update s p u).optimizerState.secondMoment =
      AdamW.secondMomentUpdate c.beta2 (toVec s.secondMoment)
        (fun i => toVec g i + c.regularization * toVec p i)
    rw [adam_update_secondMoment, hu, hb2]

/-- Preserve every persistent Adam field, including the certified powers. -/
theorem adamL2_fullState {shape : Shape} (c : AdamW.AdamConfig) (eta lam : ℝ)
    (s : AdamState shape) (p g : Weight shape)
    (hb1 : s.beta1 = c.beta1) (hb2 : s.beta2 = c.beta2)
    (hepsilon : s.epsilon = c.epsilon)
    (hlr : s.learningRate = eta * c.learningRate)
    (hlam : lam = c.regularization) :
    let result := Optim.Adam.update s p (coupledInput g p lam)
    toPaperAdam result.optimizerState result.parameters =
        AdamW.adamL2Step c eta (toPaperAdam s p) (toVec g) ∧
      fromVec (AdamW.adamL2Step c eta (toPaperAdam s p) (toVec g)).param =
        result.parameters ∧
      fromVec (AdamW.adamL2Step c eta (toPaperAdam s p) (toVec g)).firstMoment =
        result.optimizerState.firstMoment ∧
      fromVec (AdamW.adamL2Step c eta (toPaperAdam s p) (toVec g)).secondMoment =
        result.optimizerState.secondMoment ∧
      result.optimizerState.stepCount = s.stepCount + 1 ∧
      result.optimizerState.powers.first = c.beta1 ^ (s.stepCount + 1) ∧
      result.optimizerState.powers.second = c.beta2 ^ (s.stepCount + 1) ∧
      result.optimizerState.learningRate = s.learningRate ∧
      result.optimizerState.beta1 = s.beta1 ∧
      result.optimizerState.beta2 = s.beta2 ∧
      result.optimizerState.epsilon = s.epsilon := by
  classical
  have h := adamL2_toPaper c eta lam s p g hb1 hb2 hepsilon hlr hlam
  have hp := congrArg AdamW.AdamState.param h
  have hm := congrArg AdamW.AdamState.firstMoment h
  have hv := congrArg AdamW.AdamState.secondMoment h
  refine ⟨h, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl⟩
  · exact (congrArg fromVec hp).symm.trans (fromVec_toVec _)
  · exact (congrArg fromVec hm).symm.trans (fromVec_toVec _)
  · exact (congrArg fromVec hv).symm.trans (fromVec_toVec _)
  · calc
      _ = Optim.scalarPowNat s.beta1 (s.stepCount + 1) :=
        (Optim.Adam.update s p (coupledInput g p lam)).optimizerState.powers.first_eq
      _ = c.beta1 ^ (s.stepCount + 1) := by rw [scalarPowNat_real, hb1]
  · calc
      _ = Optim.scalarPowNat s.beta2 (s.stepCount + 1) :=
        (Optim.Adam.update s p (coupledInput g p lam)).optimizerState.powers.second_eq
      _ = c.beta2 ^ (s.stepCount + 1) := by rw [scalarPowNat_real, hb2]

theorem adamW_update_firstMoment {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) :
    toVec (Optim.AdamW.update s p g).optimizerState.firstMoment =
      AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec g) := by
  classical
  funext i
  change toVec (addSpec (scaleSpec s.firstMoment s.beta1)
    (scaleSpec g (1 - s.beta1))) i = _
  simp only [toVec_add, toVec_scale, AdamW.firstMomentUpdate]
  ring

theorem adamW_update_secondMoment {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) :
    toVec (Optim.AdamW.update s p g).optimizerState.secondMoment =
      AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec g) := by
  classical
  funext i
  change toVec (addSpec (scaleSpec s.secondMoment s.beta2)
    (scaleSpec (squareSpec g) (1 - s.beta2))) i = _
  simp only [toVec_add, toVec_scale, toVec_square, AdamW.secondMomentUpdate]
  ring

theorem adamW_corrected_firstMoment {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (scaleSpec (Optim.AdamW.update s p g).optimizerState.firstMoment
      (1 / (1 - s.powers.advance.first))) i =
      AdamW.biasCorrect s.beta1 (s.stepCount + 1)
        (AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec g)) i := by
  classical
  rw [toVec_scale, adamW_update_firstMoment]
  simp only [Optim.AdamPowers.first_eq, scalarPowNat_real, AdamW.biasCorrect,
    div_eq_mul_inv, one_mul]

theorem adamW_corrected_secondMoment {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (scaleSpec (Optim.AdamW.update s p g).optimizerState.secondMoment
      (1 / (1 - s.powers.advance.second))) i =
      AdamW.biasCorrect s.beta2 (s.stepCount + 1)
        (AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec g)) i := by
  classical
  rw [toVec_scale, adamW_update_secondMoment]
  simp only [Optim.AdamPowers.second_eq, scalarPowNat_real, AdamW.biasCorrect,
    div_eq_mul_inv, one_mul]

theorem adamW_update_parameter {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (i : Fin (Shape.size shape)) :
    toVec (Optim.AdamW.update s p g).parameters i =
      toVec p i - toVec p i * (s.learningRate * s.weightDecay) -
        (s.learningRate /
          (Real.sqrt (AdamW.biasCorrect s.beta2 (s.stepCount + 1)
            (AdamW.secondMomentUpdate s.beta2 (toVec s.secondMoment) (toVec g)) i)
              + s.epsilon)) *
        AdamW.biasCorrect s.beta1 (s.stepCount + 1)
          (AdamW.firstMomentUpdate s.beta1 (toVec s.firstMoment) (toVec g)) i := by
  classical
  change toVec (subSpec
    (subSpec p (scaleSpec p (s.learningRate * s.weightDecay)))
    (mulSpec
      (Optim.adaptiveLearningRate s.learningRate s.epsilon
        (scaleSpec (Optim.AdamW.update s p g).optimizerState.secondMoment
          (1 / (1 - s.powers.advance.second))))
      (scaleSpec (Optim.AdamW.update s p g).optimizerState.firstMoment
        (1 / (1 - s.powers.advance.first))))) i = _
  rw [toVec_sub, toVec_sub, toVec_scale, toVec_mul, toVec_adaptive,
    adamW_corrected_secondMoment, adamW_corrected_firstMoment]

/-- Decoupled decay: full paper-state correspondence from the actual AdamW call. -/
theorem adamW_toPaper {shape : Shape} (c : AdamW.AdamConfig) (eta : ℝ)
    (s : AdamWState shape) (p g : Weight shape)
    (hb1 : s.beta1 = c.beta1) (hb2 : s.beta2 = c.beta2)
    (hepsilon : s.epsilon = c.epsilon)
    (hlr : s.learningRate = eta * c.learningRate)
    (hdecay : s.learningRate * s.weightDecay = eta * c.regularization) :
    toPaperAdamW (Optim.AdamW.update s p g).optimizerState
        (Optim.AdamW.update s p g).parameters =
      AdamW.adamWStep c eta (toPaperAdamW s p) (toVec g) := by
  classical
  apply paperState_ext
  · rfl
  · funext i
    change toVec (Optim.AdamW.update s p g).parameters i =
      toVec p i - eta *
        (c.learningRate *
          AdamW.biasCorrect c.beta1 (s.stepCount + 1)
            (AdamW.firstMomentUpdate c.beta1 (toVec s.firstMoment) (toVec g)) i /
          (Real.sqrt (AdamW.biasCorrect c.beta2 (s.stepCount + 1)
            (AdamW.secondMomentUpdate c.beta2 (toVec s.secondMoment) (toVec g)) i)
              + c.epsilon) + c.regularization * toVec p i)
    rw [adamW_update_parameter, hdecay, hlr, hb1, hb2, hepsilon]
    simp only [div_eq_mul_inv]
    ring
  · change toVec (Optim.AdamW.update s p g).optimizerState.firstMoment =
      AdamW.firstMomentUpdate c.beta1 (toVec s.firstMoment) (toVec g)
    rw [adamW_update_firstMoment, hb1]
  · change toVec (Optim.AdamW.update s p g).optimizerState.secondMoment =
      AdamW.secondMomentUpdate c.beta2 (toVec s.secondMoment) (toVec g)
    rw [adamW_update_secondMoment, hb2]

/-- Both coordinate directions and every persistent AdamW field are retained. -/
theorem adamW_fullState {shape : Shape} (c : AdamW.AdamConfig) (eta : ℝ)
    (s : AdamWState shape) (p g : Weight shape)
    (hb1 : s.beta1 = c.beta1) (hb2 : s.beta2 = c.beta2)
    (hepsilon : s.epsilon = c.epsilon)
    (hlr : s.learningRate = eta * c.learningRate)
    (hdecay : s.learningRate * s.weightDecay = eta * c.regularization) :
    let result := Optim.AdamW.update s p g
    toPaperAdamW result.optimizerState result.parameters =
        AdamW.adamWStep c eta (toPaperAdamW s p) (toVec g) ∧
      fromVec (AdamW.adamWStep c eta (toPaperAdamW s p) (toVec g)).param =
        result.parameters ∧
      fromVec (AdamW.adamWStep c eta (toPaperAdamW s p) (toVec g)).firstMoment =
        result.optimizerState.firstMoment ∧
      fromVec (AdamW.adamWStep c eta (toPaperAdamW s p) (toVec g)).secondMoment =
        result.optimizerState.secondMoment ∧
      result.optimizerState.stepCount = s.stepCount + 1 ∧
      result.optimizerState.powers.first = c.beta1 ^ (s.stepCount + 1) ∧
      result.optimizerState.powers.second = c.beta2 ^ (s.stepCount + 1) ∧
      result.optimizerState.learningRate = s.learningRate ∧
      result.optimizerState.weightDecay = s.weightDecay ∧
      result.optimizerState.beta1 = s.beta1 ∧
      result.optimizerState.beta2 = s.beta2 ∧
      result.optimizerState.epsilon = s.epsilon := by
  classical
  have h := adamW_toPaper c eta s p g hb1 hb2 hepsilon hlr hdecay
  have hp := congrArg AdamW.AdamState.param h
  have hm := congrArg AdamW.AdamState.firstMoment h
  have hv := congrArg AdamW.AdamState.secondMoment h
  refine ⟨h, ?_, ?_, ?_, rfl, ?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · exact (congrArg fromVec hp).symm.trans (fromVec_toVec _)
  · exact (congrArg fromVec hm).symm.trans (fromVec_toVec _)
  · exact (congrArg fromVec hv).symm.trans (fromVec_toVec _)
  · calc
      _ = Optim.scalarPowNat s.beta1 (s.stepCount + 1) :=
        (Optim.AdamW.update s p g).optimizerState.powers.first_eq
      _ = c.beta1 ^ (s.stepCount + 1) := by rw [scalarPowNat_real, hb1]
  · calc
      _ = Optim.scalarPowNat s.beta2 (s.stepCount + 1) :=
        (Optim.AdamW.update s p g).optimizerState.powers.second_eq
      _ = c.beta2 ^ (s.stepCount + 1) := by rw [scalarPowNat_real, hb2]

/-- Forget only the decay coefficient; every Adam state field is retained. -/
def asAdam {shape : Shape} (s : AdamWState shape) : AdamState shape :=
  { learningRate := s.learningRate
    beta1 := s.beta1
    beta2 := s.beta2
    epsilon := s.epsilon
    firstMoment := s.firstMoment
    secondMoment := s.secondMoment
    stepCount := s.stepCount
    powers := s.powers }

@[simp] theorem coupledInput_zero {shape : Shape} (g p : Weight shape) :
    coupledInput g p 0 = g := by
  apply TorchLean.Tensor.Internal.Rep.ext
  intro coordinate
  simp [coupledInput, addSpec, scaleSpec, TorchLean.Tensor.map]

/-- At zero decay the actual AdamW and Adam calls have identical parameter,
moment, and counter projections. The cache equations in the full-state
theorems identify both sets of cached powers. -/
theorem zeroDecay_agreement {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (hdecay : s.weightDecay = 0) :
    toPaperAdamW (Optim.AdamW.update s p g).optimizerState
        (Optim.AdamW.update s p g).parameters =
      toPaperAdam (Optim.Adam.update (asAdam s) p g).optimizerState
        (Optim.Adam.update (asAdam s) p g).parameters := by
  classical
  let c : AdamW.AdamConfig :=
    ⟨s.learningRate, s.beta1, s.beta2, s.epsilon, 0⟩
  have hw :
      toPaperAdamW (Optim.AdamW.update s p g).optimizerState
          (Optim.AdamW.update s p g).parameters =
        AdamW.adamWStep c 1 (toPaperAdamW s p) (toVec g) :=
    adamW_toPaper c 1 s p g rfl rfl rfl (by ring)
      (by simp [c, hdecay])
  have ha :
      toPaperAdam (Optim.Adam.update (asAdam s) p g).optimizerState
          (Optim.Adam.update (asAdam s) p g).parameters =
        AdamW.adamL2Step c 1 (toPaperAdam (asAdam s) p) (toVec g) := by
    simpa only [coupledInput_zero] using
      (adamL2_toPaper c 1 0 (asAdam s) p g rfl rfl rfl
        (by dsimp [asAdam, c]; ring) rfl)
  rw [hw, ha]
  change AdamW.adamWStep c 1 (toPaperAdamW s p) (toVec g) =
    AdamW.adamL2Step c 1 (toPaperAdamW s p) (toVec g)
  exact (AdamW.adam_zero_decay_coincides c rfl 1 (toPaperAdamW s p) (toVec g)).symm

theorem zeroDecay_parameters {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (hdecay : s.weightDecay = 0) :
    (Optim.AdamW.update s p g).parameters =
      (Optim.Adam.update (asAdam s) p g).parameters := by
  have h := congrArg AdamW.AdamState.param
    (zeroDecay_agreement s p g hdecay)
  exact (fromVec_toVec (Optim.AdamW.update s p g).parameters).symm.trans
    ((congrArg fromVec h).trans
      (fromVec_toVec (Optim.Adam.update (asAdam s) p g).parameters))

end ModernAdamTensor
