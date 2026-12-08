import ModernMomentumTensor

/-!
Targeted exact-real checks for the shape-general momentum correspondence.
The concrete tensors have matrix shape `[2, 3]`; no theorem in the imported
construction specializes its shape to these entries. The last check separates
the paper's scaled velocity from an ordinary runtime momentum buffer when the
runtime learning rate changes between calls.
-/

noncomputable section

namespace ModernMomentumTensorChecks

open Spec TorchLean TorchLean.Tensor ModernMomentumTensor

private def gridShape : Shape := [2, 3]
private def gridParameters : Weight gridShape := Tensor.full gridShape 2
private def gridGradients : Weight gridShape := Tensor.full gridShape 3
private def gridState : RuntimeState gridShape :=
  Optim.MomentumSGD.init 1 (1 / 2) gridParameters

/-- Coupled regularization is present in the actual momentum input. -/
theorem coupled_buffer_value (i : Fin gridShape.size) :
    toVec (applyPaperSGD 1 (1 / 4) (1 / 2)
      gridState gridParameters gridGradients).optimizerState.momentumBuffer i =
        (7 : ℝ) / 4 := by
  simp [applyPaperSGD, source_buffer, gridState, gridParameters, gridGradients,
    Optim.MomentumSGD.init] <;> (try simp [toVec, Tensor.map] <;> norm_num)

/-- Decoupled decay does not enter the stored momentum tensor. -/
theorem decoupled_buffer_value (i : Fin gridShape.size) :
    toVec (applyPaperSGDW 1 (1 / 4) (1 / 2)
      gridState gridParameters gridGradients).optimizerState.momentumBuffer i =
        (3 : ℝ) / 2 := by
  simp [applyPaperSGDW, source_buffer, gridState, gridParameters, gridGradients,
    Optim.MomentumSGD.init]
  simp [div_eq_mul_inv]

theorem coupled_decoupled_buffer_differ (i : Fin gridShape.size) :
    toVec (applyPaperSGD 1 (1 / 4) (1 / 2)
      gridState gridParameters gridGradients).optimizerState.momentumBuffer i ≠
    toVec (applyPaperSGDW 1 (1 / 4) (1 / 2)
      gridState gridParameters gridGradients).optimizerState.momentumBuffer i := by
  rw [coupled_buffer_value i, decoupled_buffer_value i]
  norm_num

/-- The decoupled application subtracts decay from the pre-update parameter. -/
theorem decoupled_parameter_value (i : Fin gridShape.size) :
    toVec (applyPaperSGDW 1 (1 / 4) (1 / 2)
      gridState gridParameters gridGradients).parameters i = (1 : ℝ) / 4 := by
  simp [applyPaperSGDW, Optim.MomentumSGD.update, Optim.updateMomentumBuffer,
    gridState, gridParameters, gridGradients, Optim.MomentumSGD.init] <;>
    (try simp [toVec, Tensor.map] <;> norm_num)

/-- This ordinary source use changes `learningRate` from one to two while
retaining the unscaled momentum buffer. It is intentionally distinct from the
unit-rate paper application wrapper. -/
private def scheduleParameters : Weight gridShape := Tensor.full gridShape 0
private def scheduleFirstGradient : Weight gridShape := Tensor.full gridShape 1
private def scheduleSecondGradient : Weight gridShape := Tensor.full gridShape 0

private def ordinaryFirst : RuntimeStep gridShape :=
  Optim.MomentumSGD.update
    (Optim.MomentumSGD.init 1 1 scheduleParameters)
    scheduleParameters scheduleFirstGradient

private def ordinarySecond : RuntimeStep gridShape :=
  Optim.MomentumSGD.update
    { ordinaryFirst.optimizerState with learningRate := 2 }
    ordinaryFirst.parameters scheduleSecondGradient

private def scheduledPaper : AdamW.MomentumState gridShape.size :=
  AdamW.paperSGDStep 1 1 0 2
    (AdamW.paperSGDStep 1 1 0 1
      (initialPaperState scheduleParameters) (toVec scheduleFirstGradient))
    (toVec scheduleSecondGradient)

private def wrappedFirst : RuntimeStep gridShape :=
  applyPaperSGD 1 0 1 (Optim.MomentumSGD.init 1 1 scheduleParameters)
    scheduleParameters scheduleFirstGradient

private def wrappedSecond : RuntimeStep gridShape :=
  applyPaperSGD 1 0 2 wrappedFirst.optimizerState wrappedFirst.parameters
    scheduleSecondGradient

theorem ordinary_second_parameter (i : Fin gridShape.size) :
    toVec ordinarySecond.parameters i = -3 := by
  simp [ordinarySecond, ordinaryFirst, Optim.MomentumSGD.update,
    Optim.MomentumSGD.init, Optim.updateMomentumBuffer,
    scheduleParameters, scheduleFirstGradient, scheduleSecondGradient]
  norm_num

theorem scheduled_paper_parameter (i : Fin gridShape.size) :
    scheduledPaper.param i = -2 := by
  simp [scheduledPaper, AdamW.paperSGDStep, AdamW.paperMomentumStep,
    initialPaperState, scheduleParameters, scheduleFirstGradient,
    scheduleSecondGradient] <;> norm_num

theorem wrapped_second_parameter (i : Fin gridShape.size) :
    toVec wrappedSecond.parameters i = -2 := by
  have h := twoPaperSGDSteps 1 1 0 1 2
    (Optim.MomentumSGD.init 1 1 scheduleParameters)
    scheduleParameters scheduleFirstGradient scheduleSecondGradient rfl rfl
  have hi := congrFun (congrArg AdamW.MomentumState.param h) i
  rw [init_toPaperState] at hi
  change toVec wrappedSecond.parameters i = scheduledPaper.param i at hi
  exact hi.trans (scheduled_paper_parameter i)

/-- Changing the ordinary runtime rate does not implement the paper's
scaled-velocity recurrence in this explicit two-step instance. -/
theorem ordinary_schedule_discrepancy (i : Fin gridShape.size) :
    toVec ordinarySecond.parameters i ≠ scheduledPaper.param i := by
  rw [ordinary_second_parameter i, scheduled_paper_parameter i]
  norm_num

#check ModernMomentumTensor.init_toPaperState
#check ModernMomentumTensor.applyPaperSGD_toPaperState
#check ModernMomentumTensor.applyPaperSGDW_toPaperState
#check ModernMomentumTensor.applyPaperSGD_fullState
#check ModernMomentumTensor.applyPaperSGDW_fullState
#check ModernMomentumTensor.twoPaperSGDSteps
#check ModernMomentumTensor.twoPaperSGDWSteps
#check ModernMomentumTensor.applyPaperSGDNoMomentum_parameter
#check ModernMomentumTensor.applyPaperSGDWNoMomentum_parameter

#print axioms ModernMomentumTensor.toVec_fromVec
#print axioms ModernMomentumTensor.fromVec_toVec
#print axioms ModernMomentumTensor.init_toPaperState
#print axioms ModernMomentumTensor.source_buffer
#print axioms ModernMomentumTensor.source_parameter
#print axioms ModernMomentumTensor.applyPaperSGD_toPaperState
#print axioms ModernMomentumTensor.applyPaperSGDW_toPaperState
#print axioms ModernMomentumTensor.applyPaperSGD_fullState
#print axioms ModernMomentumTensor.applyPaperSGDW_fullState
#print axioms ModernMomentumTensor.twoPaperSGDSteps
#print axioms ModernMomentumTensor.twoPaperSGDWSteps
#print axioms ModernMomentumTensor.applyPaperSGDNoMomentum_parameter
#print axioms ModernMomentumTensor.applyPaperSGDWNoMomentum_parameter
#print axioms ModernMomentumTensorChecks.coupled_decoupled_buffer_differ
#print axioms ModernMomentumTensorChecks.wrapped_second_parameter
#print axioms ModernMomentumTensorChecks.ordinary_schedule_discrepancy

end ModernMomentumTensorChecks
