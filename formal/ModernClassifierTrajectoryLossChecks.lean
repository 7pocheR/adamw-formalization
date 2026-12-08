import ModernClassifierTrajectoryLoss

/-!
Bounded scalar and composition checks for recorded trajectory loss. The scalar
examples use actual `Tensor.scalar`, `Tensor.item` and FloatLib decoding. Only
small words and rational quantities are reduced; no classifier is numerically
executed. The projection checks take a supplied final state and do not assert
that training returned it. The main module's four whole-action theorems retain
their explicit execution and successful-trajectory hypotheses.
-/

namespace ModernClassifierTrajectoryLossChecks

open Spec TorchLean
open ModernClassifierEvaluation (Binary32)
open ModernClassifierTrainingSequence
open ModernClassifierRandomness (SeedCounter)
open ModernClassifierMeasurement (MeasurementFailure)
open ModernClassifierTrainedMeasurement
open ModernClassifierTrajectoryLoss
open AdamW.MatchedLoss

private def scalarRecord (size bits : Nat) : StepRecord where
  size := size
  loss := TorchLean.Tensor.scalar (FloatLib.Floats.ExecFloat.Binary.ofNatBits bits)

private theorem scalarRecord_size (size bits : Nat) :
    (scalarRecord size bits).size = size := rfl

/-- The scalar operation reads the exact constructed binary32 word. -/
theorem scalar_read_check (size bits : Nat) :
    lossValue? (scalarRecord size bits) =
      FloatLib.Floats.ExecFloat.Binary.toRat?
        (FloatLib.Floats.ExecFloat.Binary.ofNatBits bits : Binary32) := by
  simp only [lossValue?, scalarRecord, TorchLean.Tensor.item_scalar,
    ModernBinaryTop1.scoreValue?]

theorem zero_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0x00000000) = some 0 := by
  rw [scalar_read_check]
  decide +kernel

theorem negative_zero_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0x80000000) = some 0 := by
  rw [scalar_read_check]
  decide +kernel

theorem one_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0x3F800000) = some 1 := by
  rw [scalar_read_check]
  decide +kernel

theorem nan_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0x7FC00000) = none := by
  rw [scalar_read_check]
  decide +kernel

theorem infinity_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0x7F800000) = none := by
  rw [scalar_read_check]
  decide +kernel

theorem negative_infinity_decode_check (size : Nat) :
    lossValue? (scalarRecord size 0xFF800000) = none := by
  rw [scalar_read_check]
  decide +kernel

private theorem finite_record {size bits : Nat} {value : ℚ} (positive : 0 < size)
    (decoded : lossValue? (scalarRecord size bits) = some value) :
    decodeOne (scalarRecord size bits) = .ok { examples := size, value := value } := by
  simp only [decodeOne, scalarRecord_size, if_neg (Nat.ne_of_gt positive), decoded]

private theorem nonfinite_record {size bits : Nat} (positive : 0 < size)
    (decoded : lossValue? (scalarRecord size bits) = none) :
    decodeOne (scalarRecord size bits) = .error .nonfiniteLoss := by
  simp only [decodeOne, scalarRecord_size, if_neg (Nat.ne_of_gt positive), decoded]

theorem zero_size_record_check (bits : Nat) :
    decodeOne (scalarRecord 0 bits) = .error .nonpositiveSize := by
  rfl

/-- Size two at zero and size one at one yield the example-weighted mean 1/3. -/
theorem unequal_size_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 1 0x3F800000] =
      .ok ([{ examples := 2, value := 0 }, { examples := 1, value := 1 }], (1 / 3 : ℚ)) := by
  apply trajectoryLoss_of_decode
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 2) (zero_decode_check 2),
      finite_record (by decide : 0 < 1) (one_decode_check 1)]
  · decide +kernel

/-- An unweighted average of these two batches is a different result. -/
theorem unequal_size_not_batch_average_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 1 0x3F800000] ≠
      .ok ([{ examples := 2, value := 0 }, { examples := 1, value := 1 }], (1 / 2 : ℚ)) := by
  rw [unequal_size_check]
  intro same
  have different : (1 / 3 : ℚ) ≠ 1 / 2 := by decide +kernel
  exact different (congrArg Prod.snd (Except.ok.inj same))

/-- The zero record and both copies of the equal nonzero record are retained. -/
theorem zero_and_repeated_records_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 1 0x3F800000,
      scalarRecord 1 0x3F800000] =
      .ok ([{ examples := 2, value := 0 }, { examples := 1, value := 1 },
        { examples := 1, value := 1 }], (1 / 2 : ℚ)) := by
  apply trajectoryLoss_of_decode
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 2) (zero_decode_check 2),
      finite_record (by decide : 0 < 1) (one_decode_check 1)]
  · decide +kernel

/-- Signed zero is a finite zero loss, not a missing or invalid observation. -/
theorem signed_zero_retained_check :
    trajectoryLoss [scalarRecord 1 0x00000000, scalarRecord 1 0x80000000] =
      .ok ([{ examples := 1, value := 0 }, { examples := 1, value := 0 }], 0) := by
  apply trajectoryLoss_of_decode
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 1) (zero_decode_check 1),
      finite_record (by decide : 0 < 1) (negative_zero_decode_check 1)]
  · decide +kernel

theorem empty_rejected_check : trajectoryLoss [] = .error .empty := rfl

/-- At the same record, zero size takes precedence over its NaN loss; the later
infinite record is not used to replace this first failure. -/
theorem zero_size_first_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 0 0x7FC00000,
      scalarRecord 1 0x7F800000] = .error (.record 1 .nonpositiveSize) := by
  apply trajectoryLoss_of_failure
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 2) (zero_decode_check 2), zero_size_record_check]

/-- A NaN at original position one is retained ahead of a later invalid size. -/
theorem nan_first_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 1 0x7FC00000,
      scalarRecord 0 0x3F800000] = .error (.record 1 .nonfiniteLoss) := by
  apply trajectoryLoss_of_failure
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 2) (zero_decode_check 2),
      nonfinite_record (by decide : 0 < 1) (nan_decode_check 1)]

theorem infinity_position_two_check :
    trajectoryLoss [scalarRecord 2 0x00000000, scalarRecord 1 0x3F800000,
      scalarRecord 1 0x7F800000] = .error (.record 2 .nonfiniteLoss) := by
  apply trajectoryLoss_of_failure
  · simp
  · simp only [decodeFrom,
      finite_record (by decide : 0 < 2) (zero_decode_check 2),
      finite_record (by decide : 0 < 1) (one_decode_check 1),
      nonfinite_record (by decide : 0 < 1) (infinity_decode_check 1)]

theorem negative_infinity_position_zero_check :
    trajectoryLoss [scalarRecord 1 0xFF800000] = .error (.record 0 .nonfiniteLoss) := by
  apply trajectoryLoss_of_failure
  · simp
  · simp only [decodeFrom,
      nonfinite_record (by decide : 0 < 1) (negative_infinity_decode_check 1)]

/-- Pure projection check with a supplied state, not an assertion that a
classifier action produced that state. Any existing measurement failure remains. -/
theorem measurement_failure_retained_check {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    (final : TrainingState cfg State) (next : SeedCounter) (failure : MeasurementFailure n) :
    let result : MeasuredResult cfg State n :=
      ((([scalarRecord 2 0x00000000, scalarRecord 1 0x3F800000], final), next), .error failure)
    (withTrajectory result).1.2 = .error failure ∧
      (withTrajectory result).2 =
        .ok ([{ examples := 2, value := 0 }, { examples := 1, value := 1 }], (1 / 3 : ℚ)) := by
  exact ⟨rfl, unequal_size_check⟩

/-- An empty trajectory and a failed test measurement remain separate failures. -/
theorem independent_failures_check {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type} {n : Nat}
    (final : TrainingState cfg State) (next : SeedCounter) (failure : MeasurementFailure n) :
    let result : MeasuredResult cfg State n := ((([], final), next), .error failure)
    (withTrajectory result).1.2 = .error failure ∧
      (withTrajectory result).2 = .error .empty := by
  exact ⟨rfl, empty_rejected_check⟩

end ModernClassifierTrajectoryLossChecks
