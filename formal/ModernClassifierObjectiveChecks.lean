import ModernClassifierObjective
import ModernShakeClassifierChecks

/-!
Checks for `ModernClassifierObjective`. No classifier output, loss value or reverse direction is
computed numerically, and no builder or compilation success of the classifier is assumed. These
checks are component tests and stage facts, not observed classifier success.

- **Target words.** `binary32One` and `binary32Zero` decode to exactly `1` and `0`, by kernel
  evaluation of FloatLib's decoder; hence they differ.
- **Label/target association.** For labels `3, 7` the actual `oneHotTargets` has one at
  `(0, 3)` and `(1, 7)` and zero at `(0, 7)` and `(1, 3)`; a transposed or row-swapped
  association fails. Distinct labels give distinct rows.
- **Input order.** The actual `stateImageTarget` with three equal-shaped tensors holding three
  distinct words returns them as state, image, target; every permutation fails, because the
  slots have the same shape.
- **Seed.** On a context of two scalar positions with the loss at position 1, the actual
  `objectiveSeed` is the library's zero at position 0 and the binary32 one at position 1.
- **Shape recovery.** The actual `recoverLeading` returns the leading block, not a later entry,
  and rejects a shape mismatch and a missing entry with an error.
- **Masking.** A `false` flag gives the library's zero tensor and a `true` flag keeps the
  direction; a flag count different from the number of tensors is rejected.
- **Loss association constants.** Over `[B, 10]` the class axis `1` has extent `10` and needs no
  permutation; the batch axis has extent `B`; the mean denominator over `[2, 10]` is `20`.
- **Stage facts reusing proved results.** With the existing
  `ModernShakeClassifierChecks.classifier_length` and `classifier_flags_size`: the image and
  target references are ids 372 and 373, the flag stage never fails, and after a successful
  build, index conversion and checked compilation the whole result is determined
  (`lossAndDirections_after_compile`).
-/

namespace ModernClassifierObjectiveChecks

open Spec TorchLean
open Proofs (Idx getIdx)
open Runtime.Autograd.TypedGraph
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective

/-! ### Target words -/

theorem one_value_check :
    FloatLib.Floats.ExecFloat.Binary.toRat? binary32One = some 1 := by
  decide +kernel

theorem zero_value_check :
    FloatLib.Floats.ExecFloat.Binary.toRat? binary32Zero = some 0 := by
  decide +kernel

theorem one_ne_zero_check : binary32One ≠ binary32Zero := by
  intro same
  have value := one_value_check
  rw [same, zero_value_check] at value
  exact absurd (Option.some.inj value) (by decide)

/-! ### Label/target association -/

/-- Check labels for a batch of two: class 3 for example 0, class 7 for example 1. -/
private def sampleLabels : Fin 2 → Fin 10 := fun i => if i = 0 then 3 else 7

theorem target_entries_check :
    (TorchLean.Tensor.unstack (TorchLean.Tensor.unstack (oneHotTargets sampleLabels) 0)
        3).item = binary32One ∧
      (TorchLean.Tensor.unstack (TorchLean.Tensor.unstack (oneHotTargets sampleLabels) 0)
        7).item = binary32Zero ∧
      (TorchLean.Tensor.unstack (TorchLean.Tensor.unstack (oneHotTargets sampleLabels) 1)
        7).item = binary32One ∧
      (TorchLean.Tensor.unstack (TorchLean.Tensor.unstack (oneHotTargets sampleLabels) 1)
        3).item = binary32Zero :=
  ⟨(oneHotTargets_entry sampleLabels 0 3).trans (if_pos (by decide)),
    (oneHotTargets_entry sampleLabels 0 7).trans (if_neg (by decide)),
    (oneHotTargets_entry sampleLabels 1 7).trans (if_pos (by decide)),
    (oneHotTargets_entry sampleLabels 1 3).trans (if_neg (by decide))⟩

/-- Distinct labels give distinct one-hot rows. -/
theorem distinct_label_rows_check : oneHotRow 3 ≠ oneHotRow 7 := by
  intro same
  have atThree : (TorchLean.Tensor.unstack (oneHotRow 3) 3).item =
      (TorchLean.Tensor.unstack (oneHotRow 7) 3).item := by
    rw [same]
  rw [oneHotRow_entry, oneHotRow_entry, if_pos (show (3 : Fin 10) = 3 from rfl),
    if_neg (show ¬ ((3 : Fin 10) = 7) by decide)] at atThree
  exact one_ne_zero_check atThree

/-! ### Input order -/

/-- State, image and target slots of one shape, holding the words for one-half, one and zero:
the actual pack keeps them in that order. -/
theorem input_order_check :
    stateImageTarget
        (TorchLean.TensorPack.singleton
          (TorchLean.Tensor.full [1] ModernClassifierEvaluation.binary32Half))
        (TorchLean.Tensor.full [1] binary32One) (TorchLean.Tensor.full [1] binary32Zero) =
      (.cons (TorchLean.Tensor.full [1] ModernClassifierEvaluation.binary32Half)
        (.cons (TorchLean.Tensor.full [1] binary32One)
          (.cons (TorchLean.Tensor.full [1] binary32Zero) .nil)) :
        TorchLean.TensorPack Binary32 [[1], [1], [1]]) :=
  rfl

/-! ### Seed -/

/-- The loss at position 1 of a context of two scalar positions. -/
private def tinyLossIndex : Idx [Shape.scalar, Shape.scalar] Shape.scalar :=
  ⟨⟨1, by decide⟩, rfl⟩

/-- Position 0 of the same context. -/
private def tinyOtherIndex : Idx [Shape.scalar, Shape.scalar] Shape.scalar :=
  ⟨⟨0, by decide⟩, rfl⟩

/-- The actual seed pack: the library's zero at position 0, the binary32 one at position 1. -/
theorem seed_position_check :
    objectiveSeed tinyLossIndex =
      (.cons (TorchLean.Tensor.zeros Shape.scalar)
        (.cons (TorchLean.Tensor.scalar binary32One) .nil) :
        TorchLean.TensorPack Binary32 [Shape.scalar, Shape.scalar]) :=
  rfl

/-- The same through the general seed theorems. -/
theorem seed_reads_check :
    getIdx (objectiveSeed tinyLossIndex) tinyLossIndex = TorchLean.Tensor.scalar binary32One ∧
      getIdx (objectiveSeed tinyLossIndex) tinyOtherIndex =
        TorchLean.Tensor.zeros Shape.scalar :=
  ⟨objectiveSeed_at tinyLossIndex,
    objectiveSeed_other tinyLossIndex tinyOtherIndex (by decide)⟩

/-! ### State-shaped recovery -/

/-- The leading block of two scalars is the first one, not the second. -/
theorem recover_prefix_check :
    recoverLeading [Shape.scalar]
        (TorchLean.TensorPack.toShapeErasedArray
          (.cons (TorchLean.Tensor.scalar binary32One)
            (.cons (TorchLean.Tensor.scalar binary32Zero) .nil) :
            TorchLean.TensorPack Binary32 [Shape.scalar, Shape.scalar])) =
      .ok (.cons (TorchLean.Tensor.scalar binary32One) .nil) :=
  recoverLeading_toShapeErasedArray [Shape.scalar] [Shape.scalar] (ss := []) _

/-- A stored entry of the wrong shape is rejected. -/
theorem recover_shape_mismatch_check :
    ∃ message, recoverLeading [[2]]
        #[Spec.SomeTensor.ofTensor (TorchLean.Tensor.scalar binary32One)] = .error message :=
  ⟨_, rfl⟩

/-- A missing entry is rejected. -/
theorem recover_missing_entry_check :
    ∃ message, recoverLeading [Shape.scalar, Shape.scalar]
        #[Spec.SomeTensor.ofTensor (TorchLean.Tensor.scalar binary32One)] = .error message :=
  ⟨_, rfl⟩

/-! ### Masking -/

/-- Two equal-shaped directions, both holding the word for one. -/
private def twoDirections : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons (TorchLean.Tensor.full [1] binary32One) (.cons (TorchLean.Tensor.full [1] binary32One) .nil)

/-- A trainable position keeps its direction; a buffer position becomes the library's zero. -/
theorem mask_buffer_check :
    retainTrainable #[true, false] twoDirections =
      .ok (.cons (TorchLean.Tensor.full [1] binary32One)
        (.cons (TorchLean.Tensor.zeros [1]) .nil)) :=
  (retainTrainable_of_size #[true, false] twoDirections rfl).trans rfl

/-- One flag for two tensors is rejected. -/
theorem mask_count_check :
    ∃ message, retainTrainable #[true] twoDirections = .error message :=
  ⟨_, retainTrainable_of_size_ne #[true] twoDirections (by decide)⟩

/-! ### Loss association constants -/

/-- The class axis has extent ten: the final scale of the library's mean one-hot loss. -/
theorem class_axis_extent_check (B : Nat) : Spec.Shape.axisSize [B, 10] 1 = 10 :=
  rfl

/-- The batch axis has extent `B`; a batch-axis loss would scale by `B`, not ten. -/
theorem batch_axis_extent_check (B : Nat) : Spec.Shape.axisSize [B, 10] 0 = B :=
  rfl

/-- The class axis is already innermost: `F.logSoftmax` records no permutation. -/
theorem class_axis_innermost_check (B : Nat) :
    Spec.Shape.moveAxisToInnermostSwaps (Spec.Shape.rank [B, 10]) 1 = [] :=
  rfl

/-- The mean denominator over `[2, 10]` is all twenty entries. -/
theorem mean_denominator_check : TorchLean.Tensor.meanDenominator [2, 10] = 20 := by
  first
    | rfl
    | decide

/-! ### Stage facts for the classifier, from existing proved results -/

/-- The image and target references are ids 372 and 373, after the 372 state references. -/
theorem reference_ids_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    (imageRef B hB cfg).id = 372 ∧ (targetRef B hB cfg).id = 373 :=
  ⟨ModernShakeClassifierChecks.classifier_length B hB cfg,
    congrArg (· + 1) (ModernShakeClassifierChecks.classifier_length B hB cfg)⟩

/-- The flag stage never fails for the classifier: one flag per state tensor
(`ModernShakeClassifierChecks.classifier_flags_size`). -/
theorem classifier_flags_stage (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (directions : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg) directions =
      .ok (maskByFlags (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 directions) :=
  retainTrainable_of_size _ directions
    (ModernShakeClassifierChecks.classifier_flags_size B hB cfg)

/-- After a successful build, index conversion and checked compilation, the result is
determined: the builder's state, the index, the compilation, the loss read from its context,
the leading state block of the library's dense reverse seeded at the loss, and its positional
mask. The recovery and flag stages cannot fail. No success of any stage is asserted. -/
theorem lossAndDirections_after_compile {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (output : GraphM.Var Shape.scalar)
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
      graph.nodeShapes)
    (built : objectiveBuild B hB cfg sel = .ok (output, graph))
    (indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .ok lossIndex)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data
      (objectiveInputPack B hB cfg state images labels) env = .ok compiled) :
    lossAndDirections B hB cfg sel env state images labels =
      .ok
        { graph := graph
          lossIndex := lossIndex
          compiled := compiled
          loss := getIdx compiled.context.toPack lossIndex
          reverseDirections :=
            leadingBlock (ModernShakeClassifier.classifierShapes B hB cfg)
              [imageShape B, [B, 10]]
              (Proofs.Autograd.Algebra.GraphData.backpropAllCtx graph.data
                (objectiveInputPack B hB cfg state images labels) env
                (objectiveSeed lossIndex))
          directions :=
            maskByFlags (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
              (leadingBlock (ModernShakeClassifier.classifierShapes B hB cfg)
                [imageShape B, [B, 10]]
                (Proofs.Autograd.Algebra.GraphData.backpropAllCtx graph.data
                  (objectiveInputPack B hB cfg state images labels) env
                  (objectiveSeed lossIndex))) } := by
  rw [lossAndDirections_of_build B hB cfg sel env state images labels output graph built]
  exact objectiveBuilt_success B hB cfg graph output _ env lossIndex compiled _ _ indexed checked
    (recoverLeading_compiled B hB cfg graph _ env compiled checked (objectiveSeed lossIndex))
    (classifier_flags_stage B hB cfg _)

end ModernClassifierObjectiveChecks
