import ModernClassifierInitialization
import ModernClassifierFixture

/-!
Checks for `ModernClassifierInitialization`.

**Scalar conversion.** `hostToBinary32` on exact binary64 interchange words, by kernel evaluation
of the Lean `Float` model and the FloatLib cast:

- binary64 `1.0` (`0x3FF0000000000000`) converts exactly to binary32 `0x3F800000`, which decodes
  to the rational `1` (`one_check`);
- binary64 `0.1` (`0x3FB999999999999A`) rounds once, to nearest, to binary32 `0x3DCCCCCD`
  (`tenth_check`);
- the largest finite binary64 (`0x7FEFFFFFFFFFFFFF`) overflows to binary32 positive infinity
  `0x7F800000`: the conversion gives no finite-value guarantee (`overflow_check`);
- `Float.inf` stays positive infinity (`inf_check`), and `Float.nan` stays a NaN
  (`nan_check`). No value is filtered or replaced.

**Positional mapping.** On a two-position synthetic host pack (a vector of binary64 ones, then a
scalar NaN), the converted pack holds the converted tensor of each position at the same position,
and the NaN entry is kept as a NaN (`tiny_get_check`, `tiny_nan_check`). This is a check of the
mapping only, not a classifier initialization.

**The actual classifier, symbolically.** At the fixture configuration
`ModernClassifierFixture.fixtureConfig` and batch size one, the general theorems specialize: every
initial entry is the conversion of the library initializer's entry (`fixture_entry_check`), and
the AdamW states share the setting and counter zero at the actual trainable positions and store
them at every position (`fixture_adamW_check`). No classifier initializer is run or evaluated
here, and no initializer value is asserted.
-/

namespace ModernClassifierInitializationChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierOptimizer
open ModernClassifierOptimizerSetup
open ModernClassifierInitialization
open FloatLib.Floats (ExecFloat)

/-! ### Scalar conversion -/

/-- Binary64 one, by its interchange word. -/
def hostOne : Float := Float.ofBits 0x3FF0000000000000

/-- `1.0` converts exactly. -/
theorem one_check :
    ExecFloat.Binary.toBits32 (hostToBinary32 hostOne) = 0x3F800000 ∧
      ExecFloat.Binary.toRat? (hostToBinary32 hostOne) = some 1 := by
  decide +kernel

/-- Binary64 `0.1` rounds once, to nearest, to the binary32 word `0x3DCCCCCD`. -/
theorem tenth_check :
    ExecFloat.Binary.toBits32 (hostToBinary32 (Float.ofBits 0x3FB999999999999A)) =
      0x3DCCCCCD := by
  decide +kernel

/-- The largest finite binary64 overflows to binary32 positive infinity. -/
theorem overflow_check :
    ExecFloat.Binary.toBits32 (hostToBinary32 (Float.ofBits 0x7FEFFFFFFFFFFFFF)) =
      0x7F800000 := by
  decide +kernel

/-- Positive infinity stays positive infinity. -/
theorem inf_check : ExecFloat.Binary.toBits32 (hostToBinary32 Float.inf) = 0x7F800000 := by
  decide +kernel

/-- A NaN stays a NaN. -/
theorem nan_check : ExecFloat.Binary.isNaN (hostToBinary32 Float.nan) = true := by
  decide +kernel

/-! ### Positional mapping on a synthetic pack -/

/-- Two host positions: a vector of binary64 ones, then a scalar NaN. -/
def tinyPack : TorchLean.TensorPack Float [[2], []] :=
  .cons (TorchLean.Tensor.full [2] hostOne) (.cons (TorchLean.Tensor.scalar Float.nan) .nil)

/-- The pack after the conversion, by the same mapping as `initialState`. -/
def tinyConverted : TorchLean.TensorPack Binary32 [[2], []] :=
  tinyPack.map (fun tensor => tensorToBinary32 tensor)

/-- Each position holds the converted tensor of the same position. -/
theorem tiny_get_check :
    tinyConverted.get ⟨0, by decide⟩ = tensorToBinary32 (TorchLean.Tensor.full [2] hostOne) ∧
      tinyConverted.get ⟨1, by decide⟩ =
        tensorToBinary32 (TorchLean.Tensor.scalar Float.nan) :=
  ⟨pack_get_map (fun tensor => tensorToBinary32 tensor) tinyPack ⟨0, by decide⟩,
    pack_get_map (fun tensor => tensorToBinary32 tensor) tinyPack ⟨1, by decide⟩⟩

/-- The scalar NaN position is kept as a NaN after the conversion. -/
theorem tiny_nan_check :
    ExecFloat.Binary.isNaN (tinyConverted.get ⟨1, by decide⟩).item = true := by
  rw [tiny_get_check.2]
  show ExecFloat.Binary.isNaN
    (TorchLean.Tensor.map hostToBinary32 (TorchLean.Tensor.scalar Float.nan)).item = true
  rw [TorchLean.Tensor.item_map, TorchLean.Tensor.item_scalar]
  exact nan_check

/-! ### The actual classifier, symbolically -/

/-- At the fixture configuration and batch size one, every initial entry is the conversion of the
library initializer's entry at the same position and coordinate. -/
theorem fixture_entry_check
    (i : Fin (ModernShakeClassifier.classifierShapes 1 ModernClassifierFixture.batchOne
      ModernClassifierFixture.fixtureConfig).length)
    (c : TorchLean.Tensor.Internal.Coord
      ((ModernShakeClassifier.classifierShapes 1 ModernClassifierFixture.batchOne
        ModernClassifierFixture.fixtureConfig).get i)) :
    (initialState 1 ModernClassifierFixture.batchOne ModernClassifierFixture.fixtureConfig).get i
        c =
      hostToBinary32
        ((ModernShakeClassifier.classifierInitState 1 ModernClassifierFixture.batchOne
          ModernClassifierFixture.fixtureConfig).get i c) :=
  initialState_entry 1 ModernClassifierFixture.batchOne ModernClassifierFixture.fixtureConfig i c

/-- At the fixture configuration and batch size one, the AdamW states share the setting and counter
zero at the actual trainable positions and store them at every position. -/
theorem fixture_adamW_check (setting : AdamWSetting Binary32) :
    AdamWShared setting 0
        (ModernShakeClassifier.classifierRequiresGrad 1 ModernClassifierFixture.batchOne
          ModernClassifierFixture.fixtureConfig)
        (adamWInitialStates 1 ModernClassifierFixture.batchOne
          ModernClassifierFixture.fixtureConfig setting) ∧
      ∀ i, AdamWStoredAt setting 0
        (stateAt (adamWInitialStates 1 ModernClassifierFixture.batchOne
          ModernClassifierFixture.fixtureConfig setting) i) :=
  ⟨adamWInitialStates_shared 1 ModernClassifierFixture.batchOne
      ModernClassifierFixture.fixtureConfig setting,
    adamWInitialStates_stored 1 ModernClassifierFixture.batchOne
      ModernClassifierFixture.fixtureConfig setting⟩

end ModernClassifierInitializationChecks
