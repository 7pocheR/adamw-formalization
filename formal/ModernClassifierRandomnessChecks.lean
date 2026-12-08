import ModernClassifierRandomness
import ModernClassifierTrainingBatch

/-!
Checks for `ModernClassifierRandomness`. Each check fails under a plausible mistake in the rule. The
synthetic vector below checks the broadcast construction only; it is not empirical evidence.

- **Alpha/beta slot order** (`slot_order_check`). At block 0's actual output shape, `alpha` is the
  generated entry of slot `counter` and `beta` that of slot `counter + 1`, and the two slots
  differ. A swapped or shared assignment fails it.
- **A late block's offset** (`late_block_check`). Block 11 reads slots `counter + 22` and
  `counter + 23`. A per-block offset of `k` instead of `2 * k`, or a wrong block index, fails it.
- **Per-image broadcasting** (`per_image_check`). A synthetic `[2]` vector with entries `3` and `5`
  is broadcast to `[2, 3]`: image 0 reads `3` at channels `0` and `1`, and image 1 reads `5` at
  channels `0` and `2`. Reading entry 0 for every image fails at image 1, channel 0; reading the
  channel index, or the row-major linear index modulo 2, fails at image 0, channel 1.
- **Two preparations versus resetting the counter** (`consecutive_check`). Block 0's `alpha` reads
  slot `counter + 24` in the second preparation and `counter + 48` in the third. A counter reset
  would read slot `counter` again.
- **The consumed type** (`batch_check`). The unchanged accepted `classifierBatch`, instantiated at
  `selection B` and the environment `g`, is by its definition the accepted observer action at the
  same selection and environment, composed with the optimizer phase. No optimizer, loss, `IO` or
  chronology proof is repeated.
- **Limitation exhibit** (`seed_alias_key_check`, `seed_alias_check`). `keyOf` reads the base seed
  and the slot only through their sum. Block 0's `alpha` under base seed `1`, counter `0` is
  therefore the same tensor as block 0's `beta` under base seed `0`, counter `0`. Seed uniqueness
  is not asserted anywhere, and it does not hold for this key derivation.
-/

namespace ModernClassifierRandomnessChecks

open ModernClassifierEvaluation (Binary32)
open ModernClassifierRandomness

/-! ### Alpha/beta slot order -/

/-- At block 0's output shape, `alpha` is the entry of the tensor generated in slot `counter` and
`beta` that of slot `counter + 1`; the two slots differ. -/
theorem slot_order_check (B : Nat) (g : SeedCounter)
    (c : Spec.Shape.Coord
      (ModernShakeConvolution.outShape B (32 + 32) ModernShakeClassifier.size32 1)) :
    ((selection B).block0 g).alpha c = slotVector B g.seed g.counter (imageIndex c) ∧
      ((selection B).block0 g).beta c = slotVector B g.seed (g.counter + 1) (imageIndex c) ∧
      alphaSlot g 0 ≠ betaSlot g 0 := by
  have ha : alphaSlot g 0 = g.counter := by
    show g.counter + 2 * 0 = g.counter
    omega
  have hb : betaSlot g 0 = g.counter + 1 := by
    show g.counter + 2 * 0 + 1 = g.counter + 1
    omega
  refine ⟨?_, ?_, ?_⟩
  · rw [← ha]
    exact blockEnvironment_alpha g 0 c
  · rw [← hb]
    exact blockEnvironment_beta g 0 c
  · omega

/-! ### A late block's offset -/

/-- Block 11, at its output shape, reads `alpha` from slot `counter + 22` and `beta` from slot
`counter + 23`. -/
theorem late_block_check (B : Nat) (g : SeedCounter)
    (c : Spec.Shape.Coord (ModernShakeConvolution.outShape B 256 ModernShakeClassifier.size8 1)) :
    ((selection B).block11 g).alpha c = slotVector B g.seed (g.counter + 22) (imageIndex c) ∧
      ((selection B).block11 g).beta c =
        slotVector B g.seed (g.counter + 23) (imageIndex c) := by
  have ha : alphaSlot g 11 = g.counter + 22 := by
    show g.counter + 2 * 11 = g.counter + 22
    omega
  have hb : betaSlot g 11 = g.counter + 23 := by
    show g.counter + 2 * 11 + 1 = g.counter + 23
    omega
  refine ⟨?_, ?_⟩
  · rw [← ha]
    exact blockEnvironment_alpha g 11 c
  · rw [← hb]
    exact blockEnvironment_beta g 11 c

/-! ### Per-image broadcasting -/

/-- A synthetic two-image vector, entries `3` (image 0) and `5` (image 1), built with the library's
coordinate constructor. -/
def twoImageValues : TorchLean.Tensor Nat [2] :=
  TorchLean.Tensor.Internal.Rep.ofFn fun c : TorchLean.Tensor.Internal.Coord [2] =>
    3 + 2 * c.1.val

/-- The synthetic vector's entry for image `i` is `3 + 2 * i`. -/
theorem twoImageValues_apply (i : Fin 2) : twoImageValues (i, PUnit.unit) = 3 + 2 * i.val :=
  TorchLean.Tensor.Internal.Rep.get_ofFn
    (fun c : TorchLean.Tensor.Internal.Coord [2] => 3 + 2 * c.1.val) (i, PUnit.unit)

/-- The synthetic vector broadcast to `[2, 3]`: image 0 reads `3` at channels `0` and `1`, and image
1 reads `5` at channels `0` and `2`. -/
theorem per_image_check :
    perImage (rest := [3]) twoImageValues (0, (0, PUnit.unit)) = 3 ∧
      perImage (rest := [3]) twoImageValues (0, (1, PUnit.unit)) = 3 ∧
      perImage (rest := [3]) twoImageValues (1, (0, PUnit.unit)) = 5 ∧
      perImage (rest := [3]) twoImageValues (1, (2, PUnit.unit)) = 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    first
      | (rw [perImage_apply]; exact twoImageValues_apply _)
      | (simp [perImage_apply, imageIndex, twoImageValues_apply]; done)

/-! ### Two preparations versus resetting the counter -/

/-- Block 0's `alpha` reads slot `counter + 24` in the second preparation and `counter + 48` in the
third, under the unchanged base seed; neither is the first preparation's slot. -/
theorem consecutive_check (B : Nat) (g : SeedCounter)
    (c : Spec.Shape.Coord
      (ModernShakeConvolution.outShape B (32 + 32) ModernShakeClassifier.size32 1)) :
    ((selection B).block0 (advance g)).alpha c =
        slotVector B g.seed (g.counter + 24) (imageIndex c) ∧
      ((selection B).block0 (advance (advance g))).alpha c =
        slotVector B g.seed (g.counter + 48) (imageIndex c) ∧
      alphaSlot (advance g) 0 ≠ alphaSlot g 0 ∧
      alphaSlot (advance (advance g)) 0 ≠ alphaSlot (advance g) 0 := by
  have h0 : alphaSlot g 0 = g.counter := by
    show g.counter + 2 * 0 = g.counter
    omega
  have h1 : alphaSlot (advance g) 0 = g.counter + 24 := by
    show g.counter + 24 + 2 * 0 = g.counter + 24
    omega
  have h2 : alphaSlot (advance (advance g)) 0 = g.counter + 48 := by
    show g.counter + 24 + 24 + 2 * 0 = g.counter + 48
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← h1]
    exact blockEnvironment_alpha (advance g) 0 c
  · rw [← h2]
    exact blockEnvironment_alpha (advance (advance g)) 0 c
  · omega
  · omega

/-! ### The consumed type -/

/-- The unchanged accepted batch action consumes the generated selection with `Δ := SeedCounter`
and the environment `g`. By its definition it is the accepted observer action at the same
selection and environment, composed with the optimizer phase. -/
theorem batch_check {Output : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) (g : SeedCounter)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10)
    (optimize : ModernClassifierObservers.ClassifierObserved B hB cfg (selection B) g state
      images labels → Except String Output) :
    ModernClassifierTrainingBatch.classifierBatch B hB cfg (selection B) g state images labels
        optimize =
      ModernClassifierTrainingBatch.composeBatch
        (ModernClassifierObservers.observeClassifier B hB cfg (selection B) g state images labels)
        optimize :=
  rfl

/-! ### Limitation: keys read the base seed and the slot through their sum -/

/-- Base seed `1` at slot `0` and base seed `0` at slot `1` have the same library key. -/
theorem seed_alias_key_check : Spec.Random.keyOf 1 0 = Spec.Random.keyOf 0 1 := by
  first
    | rfl
    | decide +kernel

/-- Block 0's `alpha` under base seed `1`, counter `0` is the same coefficient tensor as block 0's
`beta` under base seed `0`, counter `0`. -/
theorem seed_alias_check (B : Nat) :
    ((selection B).block0 ⟨1, 0⟩).alpha = ((selection B).block0 ⟨0, 0⟩).beta := by
  have hKey : Spec.Random.keyOf 1 (alphaSlot ⟨1, 0⟩ 0) =
      Spec.Random.keyOf 0 (betaSlot ⟨0, 0⟩ 0) :=
    seed_alias_key_check
  show perImage (slotVector B 1 (alphaSlot ⟨1, 0⟩ 0)) =
    perImage (slotVector B 0 (betaSlot ⟨0, 0⟩ 0))
  unfold slotVector
  rw [hKey]

end ModernClassifierRandomnessChecks
