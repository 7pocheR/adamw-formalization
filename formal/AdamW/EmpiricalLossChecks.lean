import AdamW.EmpiricalLoss
import AdamW.LossArithmeticChecks

namespace AdamW.EmpiricalLoss.Checks

open BinaryFloat
open MetricArithmetic (nat64 div64)
open ExperimentComparisons

def two32 : Word binary32 := ofFields binary32 .positive 128 0 (by decide) (by decide)
def first : RawBatch := ⟨7, 0, 2, nat64 7, nat64 1, nat64 2, Examples.one32, nat64 1⟩
def second : RawBatch := ⟨7, 1, 1, nat64 7, nat64 2, nat64 1, two32, nat64 2⟩
def sizes : Fin 2 → Nat := ![2, 1]
def entries : Fin 2 → ResultEntry RawBatch :=
  ![⟨.complete, some first⟩, ⟨.complete, some second⟩]

def trace : List LossArithmetic.StepWords :=
  LossArithmetic.Checks.capture LossArithmetic.initial LossArithmetic.Checks.unequal

def finalWord : MetricArithmetic.Scalar :=
  LossArithmetic.replayFinal LossArithmetic.Checks.unequal

theorem original_unequal_batches :
    ((projectEpoch 7 sizes entries trace finalWord).map fun result =>
      (result.metric.value, result.metric.exact, result.metric.discrepancy)) =
      some (4 / 3 - 1 / (3 * 2 ^ 52), 4 / 3, -(1 / (3 * 2 ^ 52))) := by decide +kernel

example : (projectEpoch 8 sizes entries trace finalWord).isNone = true := by decide +kernel

example : (projectEpoch 7 ![1, 2] entries trace finalWord).isNone = true := by decide +kernel

example : (projectEpoch 7 sizes
    ![⟨.complete, some second⟩, ⟨.complete, some first⟩] trace finalWord).isNone = true := by
  decide +kernel

example : (projectEpoch 7 sizes
    ![⟨.complete, some first⟩, ⟨.failed, some second⟩] trace finalWord).isNone = true := by
  decide +kernel

example : (projectEpoch 7 sizes
    ![⟨.complete, some first⟩, ⟨.complete, none⟩] trace finalWord).isNone = true := by
  decide +kernel

example : (projectEpoch 7 sizes entries [] finalWord).isNone = true := by decide +kernel

example : (projectEpoch 7 sizes entries trace (nat64 2)).isNone = true := by decide +kernel

def negativeZero : RawBatch :=
  { first with criterion := Examples.zero32 .negative, scalar := Examples.zero64 .negative }

theorem negative_zero_preserved :
    ((readBatch 7 0 2 negativeZero).map LossArithmetic.Input.loss) =
        some (Examples.zero64 .negative) := by decide +kernel

theorem wrong_zero_sign_rejected :
    (readBatch 7 0 2 { negativeZero with scalar := Examples.zero64 .positive }).isNone =
      true := by decide +kernel

example : (readBatch 7 0 2 { first with criterion := Examples.nan32a }).isNone = true := by
  decide +kernel

theorem zero_based_native_counter_rejected :
    (readBatch 7 0 2 { first with iterationWord := nat64 0 }).isNone = true := by
  decide +kernel

theorem wrong_native_epoch_rejected :
    (readBatch 7 0 2 { first with epochWord := nat64 8 }).isNone = true := by
  decide +kernel

theorem wrong_native_size_rejected :
    (readBatch 7 0 2 { first with sizeWord := nat64 1 }).isNone = true := by
  decide +kernel

theorem fractional_native_counter_rejected :
    (readBatch 7 0 2 { first with iterationWord := div64 (nat64 3) (nat64 2) }).isNone =
      true := by decide +kernel

theorem nonfinite_native_size_rejected :
    (readBatch 7 0 2 { first with sizeWord := div64 (nat64 1) (nat64 0) }).isNone = true := by
  decide +kernel

end AdamW.EmpiricalLoss.Checks
