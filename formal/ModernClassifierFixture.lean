import ModernShakeClassifier

/-!
The synthetic fixture configuration of the designated Shake-Shake classifier.

`fixtureConfig` supplies every value that `ModernShakeClassifier.ClassifierConfig` requires:

- stem: convolution seed `0`; normalization momentum `0.1` and epsilon `1e-5`;
- block `k`, for `k = 0, …, 11` (`fixtureBranch`): first branch seeds `10 + 4k` and
  `11 + 4k`, second branch seeds `12 + 4k` and `13 + 4k`;
- projection shortcut of group `g`, for `g = 0, 1, 2` (`fixtureShortcut`): seeds `100 + 2g`
  and `101 + 2g`;
- head: weight seed `200` and bias seed `201`.

Every initializer scheme is `uniform (-0.1) 0.1`, every normalization momentum is `0.1` and
every normalization epsilon is `1e-5`. These are check values, not a historical or
experimental protocol.

Seeds, initializer schemes and momenta determine the library's own initial state
(`ModernShakeClassifier.classifierInitState`). An evaluation with a supplied checkpoint reads
that checkpoint's state tensors instead. Normalization layers read the epsilons; in `.eval`
each epsilon is rounded once to the scalar format (`ModernClassifierEvaluation`).

`batchOne` states that batch size one is positive.
-/

namespace ModernClassifierFixture

open Spec TorchLean TorchLean.Tensor
open Runtime.Autograd.TypedGraph

/-- The fixture batch size, one, is positive. -/
theorem batchOne : 0 < 1 := by decide

/-- Check values for one convolutional branch. -/
def fixtureBranch (seed : Nat) : ModernShakeConcreteBlock.BranchConfig where
  seed₁ := seed
  seed₂ := seed + 1
  init₁ := .uniform (-0.1) 0.1
  init₂ := .uniform (-0.1) 0.1
  momentum₁ := 0.1
  momentum₂ := 0.1
  eps₁ := 1e-5
  eps₂ := 1e-5

/-- Check values for one projection shortcut. -/
def fixtureShortcut (seed : Nat) : ModernShakeConcreteBlock.ShortcutConfig where
  seed₁ := seed
  seed₂ := seed + 1
  init₁ := .uniform (-0.1) 0.1
  init₂ := .uniform (-0.1) 0.1
  momentum := 0.1
  eps := 1e-5

/-- The fixture configuration: the stem, the two branches of every block, the
three projection shortcuts and the head. Check values only. -/
def fixtureConfig : ModernShakeClassifier.ClassifierConfig where
  stem := { seed := 0, init := .uniform (-0.1) 0.1, momentum := 0.1, eps := 1e-5 }
  blocks := fun k =>
    { first := fixtureBranch (10 + 4 * k.val), second := fixtureBranch (12 + 4 * k.val) }
  shortcuts := fun g => fixtureShortcut (100 + 2 * g.val)
  head :=
    { weightSeed := 200, biasSeed := 201, weightInit := .uniform (-0.1) 0.1,
      biasInit := .uniform (-0.1) 0.1 }

end ModernClassifierFixture
