import ModernAdamTensor

/-! Small discriminating consequences of the arbitrary-shape construction. -/

noncomputable section

namespace ModernAdamTensorChecks

open Spec TorchLean TorchLean.Tensor ModernAdamTensor

theorem matrix23_roundtrip (w : Weight [2, 3]) : fromVec (toVec w) = w :=
  fromVec_toVec w

theorem zeroAxis_roundtrip (w : Weight [2, 0, 3]) : fromVec (toVec w) = w :=
  fromVec_toVec w

private def parameter : Weight [1] := Tensor.full [1] 1
private def direction : Weight [1] := Tensor.full [1] 0
private def paperConfig : AdamW.AdamConfig := ⟨1, 0, 0, 1, 1⟩
private def coupledState : AdamState [1] :=
  Optim.Adam.init 1 0 0 1 parameter
private def decoupledState : AdamWState [1] :=
  Optim.AdamW.init 1 1 0 0 1 parameter

private theorem parameter_coords :
    toVec parameter = (fun _ : Fin 1 => 1) := by
  funext i
  simp [parameter]

private theorem direction_coords :
    toVec direction = (fun _ : Fin 1 => 0) := by
  funext i
  simp [direction]

private theorem coupled_initial :
    toPaperAdam coupledState parameter =
      AdamW.initialAdamState (fun _ : Fin 1 => 1) := by
  rw [coupledState, adam_init_toPaper, parameter_coords]
  rfl

private theorem decoupled_initial :
    toPaperAdamW decoupledState parameter =
      AdamW.initialAdamState (fun _ : Fin 1 => 1) := by
  rw [decoupledState, adamW_init_toPaper, parameter_coords]
  rfl

/-- The L2 term is genuinely sent to the actual Adam call. -/
theorem coupled_input_differs_from_raw :
    coupledInput direction parameter 1 ≠ direction := by
  intro h
  let i : Fin (Shape.size [1]) := ⟨0, by decide⟩
  have hi := congrFun (congrArg toVec h) i
  have hp : toVec parameter i = (1 : ℝ) :=
    congrFun parameter_coords i
  have hg : toVec direction i = (0 : ℝ) :=
    congrFun direction_coords i
  rw [coupledInput_toVec] at hi
  change toVec direction i + 1 * toVec parameter i =
    toVec direction i at hi
  rw [hp, hg] at hi
  norm_num at hi

/-- A reachable first update separates the two actual pinned calls.
Both calls consume the same supplied direction; it need not be a derivative. -/
theorem actual_first_step_separation :
    (Optim.Adam.update coupledState parameter
      (coupledInput direction parameter 1)).parameters ≠
    (Optim.AdamW.update decoupledState parameter direction).parameters := by
  intro h
  have hc := congrArg AdamW.AdamState.param
    (adamL2_toPaper paperConfig 1 1 coupledState parameter direction
      rfl rfl rfl (by change (1 : ℝ) = 1 * 1; ring) rfl)
  change toVec (Optim.Adam.update coupledState parameter
      (coupledInput direction parameter 1)).parameters =
    (AdamW.adamL2Step paperConfig 1
      (toPaperAdam coupledState parameter) (toVec direction)).param at hc
  rw [coupled_initial, direction_coords] at hc
  have hw := congrArg AdamW.AdamState.param
    (adamW_toPaper paperConfig 1 decoupledState parameter direction
      rfl rfl rfl (by change (1 : ℝ) = 1 * 1; ring)
      (by change (1 : ℝ) * 1 = 1 * 1; ring))
  change toVec (Optim.AdamW.update decoupledState parameter direction).parameters =
    (AdamW.adamWStep paperConfig 1
      (toPaperAdamW decoupledState parameter) (toVec direction)).param at hw
  rw [decoupled_initial, direction_coords] at hw
  have hPaper := hc.symm.trans ((congrArg toVec h).trans hw)
  exact AdamW.adam_first_step_separation hPaper

/-- With zero decay, the actual calls agree for every shape and supplied direction. -/
theorem zero_decay_parameters {shape : Shape} (s : AdamWState shape)
    (p g : Weight shape) (h : s.weightDecay = 0) :
    (Optim.AdamW.update s p g).parameters =
      (Optim.Adam.update (asAdam s) p g).parameters :=
  zeroDecay_parameters s p g h

end ModernAdamTensorChecks
