import ModernClassifierStateTransport
import ModernClassifierEvaluation

/-!
Checks for `ModernClassifierStateTransport`, derived from its definitions. No
classifier output is computed, no graph is built or executed, and no initial
tensor or kernel-shape tensor is evaluated. Batch sizes 128 (a full batch),
16 (a final partial batch) and 1 are check values only; no dataset or batch
assembly is modeled.

- **State shapes.** The state lists at 128, 16 and 1 are equal, and each reads
  as `batchFreeShapes`. That list has 372 positions, the count derived
  independently by `ModernShakeClassifierChecks.classifier_length`.
- **The image input is not batch-free.** The image shapes `[128, 3, 32, 32]`
  and `[16, 3, 32, 32]` differ, so the two graph input lists
  `classifierInputs` differ. Only the state part transports; each evaluation
  receives its own image batch.
- **Equal-shaped positions.** Stem positions 1 (convolution bias) and 2
  (normalization scale) both have shape `[16]`. They are distinct typed
  positions at every batch size, so they have the same type and could be
  swapped without a type error. Transport from 128 to 16 maps position 1 to
  position 1, not to position 2. For every checkpoint whose two entries
  differ, the state supplied at 16 holds the bias at the bias position and not
  the scale.
- **Non-vacuity.** A concrete batch-free pack over `Nat` (ones at the bias,
  twos at the scale, zeros elsewhere) satisfies that hypothesis, and its
  transported bias entry is the ones tensor, not the twos tensor.
- **Full batches.** Transport to the checkpoint's own batch size is the
  identity, and transport to 16 and back is the identity.
- **Designated evaluation input.** At batch 16, the designated
  `ModernClassifierEvaluation.evaluationInputs` built from the transported
  checkpoint splits into exactly that state and the tail images. At every
  batch-free position its state part holds the checkpoint's tensor. The
  designated `evaluateBatch` accepts the transported checkpoint; this is a
  typing check only.

None of these checks relates the scores of evaluations at different batch
sizes.
-/

namespace ModernClassifierStateTransportChecks

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open ModernShakeClassifier
open ModernClassifierStateTransport

/-! ### Batch sizes (check values only) -/

/-- A full evaluation batch of 128 examples. -/
theorem batch128_pos : 0 < 128 := by decide

/-- A final partial batch of 16 examples. -/
theorem batch16_pos : 0 < 16 := by decide

/-- Batch one. -/
theorem batch1_pos : 0 < 1 := by decide

/-! ### The state shape lists agree -/

theorem state_shapes_full_tail (cfg : ClassifierConfig) :
    classifierShapes 128 batch128_pos cfg = classifierShapes 16 batch16_pos cfg :=
  classifierShapes_batch_eq 128 16 batch128_pos batch16_pos cfg

theorem state_shapes_one_full (cfg : ClassifierConfig) :
    classifierShapes 1 batch1_pos cfg = classifierShapes 128 batch128_pos cfg :=
  classifierShapes_batch_eq 1 128 batch1_pos batch128_pos cfg

theorem state_shapes_tail_batch_free (cfg : ClassifierConfig) :
    classifierShapes 16 batch16_pos cfg = batchFreeShapes :=
  classifierShapes_eq 16 batch16_pos cfg

/-! ### Lengths of the batch-free component lists

Counted structurally. `List.length_append` splits each appended list, and
`rfl` counts only the explicit component lists, of at most 14 entries. No
entry is evaluated, and the 372-entry spine is never unfolded as one term. -/

/-- Length of two appended lists (`List.length_append`). -/
theorem length_append_two (a b : List Shape) : (a ++ b).length = a.length + b.length := by
  simp only [List.length_append]

/-- Length of three right-nested appended lists. -/
theorem length_append_three (a b c : List Shape) :
    (a ++ (b ++ c)).length = a.length + (b.length + c.length) := by
  simp only [List.length_append]

/-- Length of four right-nested appended lists. -/
theorem length_append_four (a b c d : List Shape) :
    (a ++ (b ++ (c ++ d))).length = a.length + (b.length + (c.length + d.length)) := by
  simp only [List.length_append]

/-- Length of five right-nested appended lists. -/
theorem length_append_five (a b c d e : List Shape) :
    (a ++ (b ++ (c ++ (d ++ e)))).length =
      a.length + (b.length + (c.length + (d.length + e.length))) := by
  simp only [List.length_append]

/-- A convolutional branch: for each of its two convolutions, weight and bias,
then the normalization's scale, bias, running mean, running variance and
momentum. -/
theorem branchStateShapes_length (inC outC : Nat) : (branchStateShapes inC outC).length = 14 :=
  rfl

/-- The projection shortcut: two convolution weights and biases, then the five
normalization entries. -/
theorem shortcutStateShapes_length (inC halfC : Nat) :
    (shortcutStateShapes inC halfC).length = 9 :=
  rfl

/-- The stem: convolution weight and bias, then five normalization entries. -/
theorem stemStateShapes_length : stemStateShapes.length = 7 :=
  rfl

/-- The head: linear weight and bias. -/
theorem headStateShapes_length : headStateShapes.length = 2 :=
  rfl

/-- A group's first block: shortcut 9, then two branches of 14. -/
theorem projectionBlockStateShapes_length (inC halfC : Nat) :
    (projectionBlockStateShapes inC halfC).length = 37 :=
  calc (projectionBlockStateShapes inC halfC).length
      = (shortcutStateShapes inC halfC).length +
          ((branchStateShapes inC (halfC + halfC)).length +
            (branchStateShapes inC (halfC + halfC)).length) :=
        length_append_three (shortcutStateShapes inC halfC)
          (branchStateShapes inC (halfC + halfC)) (branchStateShapes inC (halfC + halfC))
    _ = 9 + (14 + 14) := by
        rw [shortcutStateShapes_length inC halfC, branchStateShapes_length inC (halfC + halfC)]
    _ = 37 := rfl

/-- An identity block: two branches of 14. -/
theorem identityBlockStateShapes_length (C : Nat) :
    (identityBlockStateShapes C).length = 28 :=
  calc (identityBlockStateShapes C).length
      = (branchStateShapes C C).length + (branchStateShapes C C).length :=
        length_append_two (branchStateShapes C C) (branchStateShapes C C)
    _ = 14 + 14 := by
        rw [branchStateShapes_length C C]
    _ = 28 := rfl

/-- A group: its projection block of 37, then three identity blocks of 28. -/
theorem groupStateShapes_length (inC halfC outC : Nat) :
    (groupStateShapes inC halfC outC).length = 121 :=
  calc (groupStateShapes inC halfC outC).length
      = (projectionBlockStateShapes inC halfC).length +
          ((identityBlockStateShapes outC).length +
            ((identityBlockStateShapes outC).length +
              (identityBlockStateShapes outC).length)) :=
        length_append_four (projectionBlockStateShapes inC halfC)
          (identityBlockStateShapes outC) (identityBlockStateShapes outC)
          (identityBlockStateShapes outC)
    _ = 37 + (28 + (28 + 28)) := by
        rw [projectionBlockStateShapes_length inC halfC, identityBlockStateShapes_length outC]
    _ = 121 := rfl

/-- The batch-free list has 372 positions: stem 7, three groups of
37 + 3 × 28 = 121, head 2. -/
theorem batchFreeShapes_length : batchFreeShapes.length = 372 :=
  calc batchFreeShapes.length
      = stemStateShapes.length + ((groupStateShapes 16 32 64).length +
          ((groupStateShapes 64 64 128).length +
            ((groupStateShapes 128 128 256).length + headStateShapes.length))) :=
        length_append_five stemStateShapes (groupStateShapes 16 32 64)
          (groupStateShapes 64 64 128) (groupStateShapes 128 128 256) headStateShapes
    _ = 7 + (121 + (121 + (121 + 2))) := by
        rw [stemStateShapes_length, groupStateShapes_length 16 32 64,
          groupStateShapes_length 64 64 128, groupStateShapes_length 128 128 256,
          headStateShapes_length]
    _ = 372 := rfl

/-! ### The image input is not batch-free -/

/-- The image batch shapes at 128 and 16 differ in their leading axis. -/
theorem image_shapes_ne :
    ModernShakeConvolution.inputShape 128 3 size32 ≠
      ModernShakeConvolution.inputShape 16 3 size32 := by
  intro h
  first
    | exact absurd (List.cons.inj h).1 (by decide)
    | exact absurd (congrArg List.head? h) (by decide)

/-- The graph input lists (state, then image) at 128 and 16 differ. There is
no transport of the whole input pack; only its state part is batch-free. -/
theorem inputs_ne (cfg : ClassifierConfig) :
    classifierInputs 128 batch128_pos cfg ≠ classifierInputs 16 batch16_pos cfg := by
  intro h
  have joined : batchFreeShapes ++ [ModernShakeConvolution.inputShape 128 3 size32] =
      batchFreeShapes ++ [ModernShakeConvolution.inputShape 16 3 size32] := by
    have inputs : classifierShapes 128 batch128_pos cfg ++
          [ModernShakeConvolution.inputShape 128 3 size32] =
        classifierShapes 16 batch16_pos cfg ++
          [ModernShakeConvolution.inputShape 16 3 size32] := h
    rw [classifierShapes_eq 128 batch128_pos cfg, classifierShapes_eq 16 batch16_pos cfg]
      at inputs
    exact inputs
  exact image_shapes_ne (List.cons.inj (List.append_cancel_left joined)).1

/-! ### Two state positions of equal shape -/

/-- Stem position 1, the convolution bias, of shape `[16]`. -/
def stemBias : Idx stemStateShapes [16] := ⟨⟨1, by decide⟩, rfl⟩

/-- Stem position 2, the normalization scale, also of shape `[16]`. -/
def stemScale : Idx stemStateShapes [16] := ⟨⟨2, by decide⟩, rfl⟩

/-- The batch-free shapes after the stem. -/
abbrev afterStem : List Shape :=
  groupStateShapes 16 32 64 ++
    (groupStateShapes 64 64 128 ++ (groupStateShapes 128 128 256 ++ headStateShapes))

/-- A stem position as a position of the batch-free list (library
`Idx.weaken`). -/
def inBatchFree {s : Shape} (index : Idx stemStateShapes s) : Idx batchFreeShapes s :=
  Proofs.Idx.weaken index afterStem

/-- At every batch size the bias is position 1 and the scale is position 2. -/
theorem bias_scale_positions (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    (stateIdx B hB cfg (inBatchFree stemBias)).i.val = 1 ∧
      (stateIdx B hB cfg (inBatchFree stemScale)).i.val = 2 :=
  ⟨rfl, rfl⟩

/-- Same type, different positions. -/
theorem bias_ne_scale (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    stateIdx B hB cfg (inBatchFree stemBias) ≠ stateIdx B hB cfg (inBatchFree stemScale) := by
  intro h
  have positions : (1 : Nat) = 2 :=
    (bias_scale_positions B hB cfg).1.symm.trans
      ((congrArg (fun index : Idx (classifierShapes B hB cfg) [16] => index.i.val) h).trans
        (bias_scale_positions B hB cfg).2)
  exact absurd positions (by decide)

/-- Transport from 128 to 16 keeps the bias position. -/
theorem transport_bias_index (cfg : ClassifierConfig) :
    transportIdx 16 batch16_pos (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) =
      stateIdx 16 batch16_pos cfg (inBatchFree stemBias) :=
  transportIdx_stateIdx 128 batch128_pos 16 batch16_pos cfg (inBatchFree stemBias)

/-- Transport from 128 to 16 does not send the bias position to the scale
position, although both have shape `[16]`. -/
theorem transport_bias_index_ne_scale (cfg : ClassifierConfig) :
    transportIdx 16 batch16_pos (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) ≠
      stateIdx 16 batch16_pos cfg (inBatchFree stemScale) := by
  rw [transport_bias_index cfg]
  exact bias_ne_scale 16 batch16_pos cfg

/-- For every checkpoint at 128 whose bias and scale differ, the state
supplied at 16 holds the bias at the bias position and not the scale. -/
theorem transport_keeps_bias {α : Type} [TorchLean.Storage α] (cfg : ClassifierConfig)
    (checkpoint : TorchLean.TensorPack α (classifierShapes 128 batch128_pos cfg))
    (distinct : getIdx checkpoint (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) ≠
      getIdx checkpoint (stateIdx 128 batch128_pos cfg (inBatchFree stemScale))) :
    getIdx (transport 16 batch16_pos checkpoint)
        (stateIdx 16 batch16_pos cfg (inBatchFree stemBias)) =
      getIdx checkpoint (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) ∧
    getIdx (transport 16 batch16_pos checkpoint)
        (stateIdx 16 batch16_pos cfg (inBatchFree stemBias)) ≠
      getIdx checkpoint (stateIdx 128 batch128_pos cfg (inBatchFree stemScale)) := by
  have same := getIdx_transport_stateIdx 16 batch16_pos checkpoint (inBatchFree stemBias)
  exact ⟨same, fun equal => distinct (same.symm.trans equal)⟩

/-! ### A concrete pack with different equal-shaped entries -/

/-- The ones tensor and the twos tensor of shape `[16]` differ (their first
entries are `1` and `2`). -/
theorem ones_ne_twos :
    TorchLean.Tensor.full [16] (1 : Nat) ≠ TorchLean.Tensor.full [16] (2 : Nat) := by
  intro h
  have entryOne : TorchLean.Tensor.getScalar (TorchLean.Tensor.full [16] (1 : Nat)) 0 = 1 :=
    TorchLean.Tensor.getScalar_full 16 1 0
  have entryTwo : TorchLean.Tensor.getScalar (TorchLean.Tensor.full [16] (2 : Nat)) 0 = 2 :=
    TorchLean.Tensor.getScalar_full 16 2 0
  have values : (1 : Nat) = 2 :=
    entryOne.symm.trans
      ((congrArg (fun t : TorchLean.Tensor Nat [16] => TorchLean.Tensor.getScalar t 0) h).trans
        entryTwo)
  exact absurd values (by decide)

/-- A batch-free pack over `Nat`: the zero tensor at the stem weight, ones at
the stem bias, twos at the stem scale, and zero tensors at every later
position. -/
def distinctPack : TorchLean.TensorPack Nat batchFreeShapes :=
  .cons (TorchLean.Tensor.full _ 0)
    (.cons (TorchLean.Tensor.full [16] 1)
      (.cons (TorchLean.Tensor.full [16] 2) (TorchLean.TensorPack.fill 0)))

theorem distinctPack_bias :
    getIdx distinctPack (inBatchFree stemBias) = TorchLean.Tensor.full [16] 1 :=
  rfl

theorem distinctPack_scale :
    getIdx distinctPack (inBatchFree stemScale) = TorchLean.Tensor.full [16] 2 :=
  rfl

/-- The pack read as the state at batch 128. -/
def distinctAt128 (cfg : ClassifierConfig) :
    TorchLean.TensorPack Nat (classifierShapes 128 batch128_pos cfg) :=
  TorchLean.TensorPack.cast (classifierShapes_eq 128 batch128_pos cfg).symm distinctPack

theorem distinctAt128_bias (cfg : ClassifierConfig) :
    getIdx (distinctAt128 cfg) (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) =
      TorchLean.Tensor.full [16] 1 :=
  (getIdx_cast (classifierShapes_eq 128 batch128_pos cfg).symm distinctPack
    (inBatchFree stemBias)).trans distinctPack_bias

theorem distinctAt128_scale (cfg : ClassifierConfig) :
    getIdx (distinctAt128 cfg) (stateIdx 128 batch128_pos cfg (inBatchFree stemScale)) =
      TorchLean.Tensor.full [16] 2 :=
  (getIdx_cast (classifierShapes_eq 128 batch128_pos cfg).symm distinctPack
    (inBatchFree stemScale)).trans distinctPack_scale

/-- The hypothesis of `transport_keeps_bias` holds for this pack. -/
theorem distinctAt128_distinct (cfg : ClassifierConfig) :
    getIdx (distinctAt128 cfg) (stateIdx 128 batch128_pos cfg (inBatchFree stemBias)) ≠
      getIdx (distinctAt128 cfg) (stateIdx 128 batch128_pos cfg (inBatchFree stemScale)) := by
  rw [distinctAt128_bias cfg, distinctAt128_scale cfg]
  exact ones_ne_twos

/-- Transported to batch 16, the bias position holds the ones tensor and not
the twos tensor of the equal-shaped scale position. -/
theorem distinctAt128_transport (cfg : ClassifierConfig) :
    getIdx (transport 16 batch16_pos (distinctAt128 cfg))
        (stateIdx 16 batch16_pos cfg (inBatchFree stemBias)) =
      TorchLean.Tensor.full [16] 1 ∧
    getIdx (transport 16 batch16_pos (distinctAt128 cfg))
        (stateIdx 16 batch16_pos cfg (inBatchFree stemBias)) ≠
      TorchLean.Tensor.full [16] 2 := by
  obtain ⟨same, _⟩ := transport_keeps_bias cfg (distinctAt128 cfg) (distinctAt128_distinct cfg)
  have value := same.trans (distinctAt128_bias cfg)
  exact ⟨value, fun equal => ones_ne_twos (value.symm.trans equal)⟩

/-! ### Full batches -/

/-- A full batch at the checkpoint's own batch size receives the checkpoint
itself. -/
theorem full_batch_identity {α : Type} [TorchLean.Storage α] (cfg : ClassifierConfig)
    (checkpoint : TorchLean.TensorPack α (classifierShapes 128 batch128_pos cfg)) :
    transport 128 batch128_pos checkpoint = checkpoint :=
  transport_self checkpoint

/-- Transport to the tail batch size and back returns the checkpoint. -/
theorem tail_round_trip {α : Type} [TorchLean.Storage α] (cfg : ClassifierConfig)
    (checkpoint : TorchLean.TensorPack α (classifierShapes 128 batch128_pos cfg)) :
    transport 128 batch128_pos (transport 16 batch16_pos checkpoint) = checkpoint :=
  transport_symm 16 batch16_pos checkpoint

/-! ### The designated evaluation input at the tail batch size -/

/-- At batch 16, the designated `evaluationInputs` built from the transported
checkpoint splits into exactly that state and the tail images. At every
batch-free position, its state part holds the checkpoint's tensor. -/
theorem tail_evaluation_inputs (cfg : ClassifierConfig)
    (checkpoint : TorchLean.TensorPack ModernClassifierEvaluation.Binary32
      (classifierShapes 128 batch128_pos cfg))
    (tailImages : TorchLean.Tensor ModernClassifierEvaluation.Binary32
      (ModernShakeConvolution.inputShape 16 3 size32))
    {s : Shape} (index : Idx batchFreeShapes s) :
    TorchLean.TensorPack.split (ss₁ := classifierShapes 16 batch16_pos cfg)
        (ss₂ := [ModernShakeConvolution.inputShape 16 3 size32])
        (ModernClassifierEvaluation.evaluationInputs 16 batch16_pos cfg
          (transport 16 batch16_pos checkpoint) tailImages) =
      (transport 16 batch16_pos checkpoint, TorchLean.TensorPack.singleton tailImages) ∧
    getIdx (TorchLean.TensorPack.split (ss₁ := classifierShapes 16 batch16_pos cfg)
        (ss₂ := [ModernShakeConvolution.inputShape 16 3 size32])
        (ModernClassifierEvaluation.evaluationInputs 16 batch16_pos cfg
          (transport 16 batch16_pos checkpoint) tailImages)).1
        (stateIdx 16 batch16_pos cfg index) =
      getIdx checkpoint (stateIdx 128 batch128_pos cfg index) := by
  have splitEq := ModernClassifierEvaluation.evaluationInputs_split 16 batch16_pos cfg
    (transport 16 batch16_pos checkpoint) tailImages
  refine ⟨splitEq, ?_⟩
  have statePart := congrArg Prod.fst splitEq
  exact (congrArg (fun state => getIdx state (stateIdx 16 batch16_pos cfg index))
    statePart).trans (getIdx_transport_stateIdx 16 batch16_pos checkpoint index)

/-! Typing check only: the designated evaluation accepts the transported
checkpoint at the tail batch size. Nothing is evaluated. -/

example (cfg : ClassifierConfig)
    (checkpoint : TorchLean.TensorPack ModernClassifierEvaluation.Binary32
      (classifierShapes 128 batch128_pos cfg))
    (tailImages : TorchLean.Tensor ModernClassifierEvaluation.Binary32
      (ModernShakeConvolution.inputShape 16 3 size32)) :
    Except ModernClassifierEvaluation.EvaluationFailure (Fin 16 → ModernTop1.ScoreRow) :=
  ModernClassifierEvaluation.evaluateBatch 16 batch16_pos cfg
    (transport 16 batch16_pos checkpoint) tailImages

end ModernClassifierStateTransportChecks
