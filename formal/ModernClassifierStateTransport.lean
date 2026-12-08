import ModernShakeClassifier

/-!
One supplied classifier checkpoint at every positive evaluation batch size.

A complete finite test-error measurement must evaluate every full batch and
the final partial batch with the same supplied checkpoint. Defining that
complete measurement remains an integration obligation. The designated
evaluation, `ModernClassifierEvaluation.evaluateBatch B hB cfg state images`,
types its state as `TensorPack Binary32 (classifierShapes B hB cfg)`: the type
is indexed by the batch size `B`. This module establishes, from the actual
definitions, that the index does not change the state list, and transports one
supplied pack between positive batch sizes at the same configuration.

**Determination.** For positive `B` and `B'` and the same `cfg`,
`classifierShapes B hB cfg = classifierShapes B' hB' cfg`
(`classifierShapes_batch_eq`). No layer that owns state uses its batch
argument in its `stateShapes` field:

- library `Layers.conv` (`ConvPool.lean:59-65`) owns
  `[(kernel.to Shape).prependDim inC |>.prependDim outC, [outC]]`;
- library `Layers.batchNorm` (`Normalization.lean:176-189`) owns `[channels]`
  four times, then the scalar momentum `[]`;
- library `nn.Impl.linear` (`Impl.lean:100-114`) owns
  `[[outputWidth, inputWidth], [outputWidth]]`;
- `Layers.relu`, `Layers.avgPool`, `nn.Impl.flattenAfter`, the frozen
  `alignLayer` and `shiftLayer`, and the identity shortcut own no state;
- `Seq.stateShapes` concatenates the layer lists in order (`Seq.lean:61-63`).

The batch size enters the following parts of the classifier, none of which
is a state shape:

- the layers' input and output types;
- program arguments, such as `flattenAfter [B]` and the linear layer's
  `batchShape := [B]`, and BatchNorm's training-mode buffer-update sample count;
- proof arguments: BatchNorm well-formedness and the alignment equalities;
- the selector types `BlockSelection α Δ B`.

The image input `[B, 3, 32, 32]` therefore differs between batch sizes; only
the state part is batch-free.

**Explicit batch-free list.** `batchFreeShapes` is the classifier state with
no batch size: stem, groups one to three, head, in reference order. The
component equations use the following existing lemmas or definitional
equality:

- `ModernShakeConvolution.branch_stateShapes` for every convolutional branch;
- `ModernShakeConcreteBlock.projectionSkip_stateShapes` and
  `ModernShakeShortcut.projection_stateShapes` for the projection shortcut;
- `ModernShakeConcreteBlock.identitySkip_stateShapes` for the identity
  shortcut.

The stem and head equations are definitional. No graph is executed; the
statements do not require concrete initial tensor values or expansion of the
kernel-shape tensors (`kernel3.to Shape`, `kernel1.to Shape`). The list happens
not to mention the configuration either, but
nothing below requires that: the equality, the transport and all its theorems
are stated at one fixed `cfg`.

**Transport.** `transport B' hB' state` is `TensorPack.cast` along
`classifierShapes_batch_eq`. It preserves every tensor and its ordered state
position:

- `getIdx_transport`: reading the transported pack at the transported typed
  index (`transportIdx`, same position, same shape) gives the original tensor;
- `getIdx_transport_stateIdx` states this for positions named in the
  batch-free list; `stateIdx_toBatchFree` shows those names cover every
  position;
- `get_transport_heq` and `transport_heq` give the positional and whole-pack
  heterogeneous equalities;
- `transport_unique`: the transport is the only pack with per-position
  preservation;
- identity (`transport_self`), composition (`transport_transport`), round trip
  (`transport_symm`) and `transportEquiv`.

**Not established.** Equality of evaluated scores across batch sizes. The
evaluation at each batch size builds its own graph over a different input
context with its own selectors, so state transport alone says nothing about
the rows it produces. Also not established: checkpoint decoding, provenance or
selection; initialization or training; input collation, dataset coverage or
batch assembly; model execution; aggregation; and any native or historical
behavior.
-/

namespace ModernClassifierStateTransport

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open ModernShakeClassifier

/-! ### Batch-free state shapes of the components -/

/-- State of a group: its projection block, then three identity blocks. -/
abbrev groupStateShapes (inC halfC outC : Nat) : List Shape :=
  projectionBlockStateShapes inC halfC ++
    (identityBlockStateShapes outC ++
      (identityBlockStateShapes outC ++ identityBlockStateShapes outC))

/-- State of the stem: convolution weight and bias, then normalization scale,
bias, running mean, running variance and momentum. -/
abbrev stemStateShapes : List Shape :=
  [((ModernShakeConvolution.kernel3.to Shape).prependDim 3).prependDim 16, [16],
    [16], [16], [16], [16], []]

/-- State of the head: the linear weight `[10, size [256, 1, 1]]` and bias
`[10]`. The size is left unevaluated. -/
abbrev headStateShapes : List Shape :=
  [[10, Spec.Shape.size [256, 1, 1]], [10]]

/-- The classifier state with no batch size: stem, group one (16 → 64), group
two (64 → 128), group three (128 → 256), head, in reference order. -/
abbrev batchFreeShapes : List Shape :=
  stemStateShapes ++
    (groupStateShapes 16 32 64 ++
      (groupStateShapes 64 64 128 ++ (groupStateShapes 128 128 256 ++ headStateShapes)))

/-! ### Component equations -/

section Group

variable {B inC halfC outC : Nat} {inSize : Tensor Nat [2]} {stride : Nat}
  {outSize : Tensor Nat [2]}

/-- A group owns the batch-free group state for every geometry value of its
type: the batch size of the geometry does not occur on the right. -/
theorem groupShapes_eq (g : GroupGeometry B inC halfC outC inSize stride outSize)
    (cfgS : ModernShakeConcreteBlock.ShortcutConfig) (cfg₀ cfg₁ cfg₂ cfg₃ : BlockConfig) :
    groupShapes g cfgS cfg₀ cfg₁ cfg₂ cfg₃ = groupStateShapes inC halfC outC := by
  first
    | show projectionShapes g cfgS cfg₀ ++
          (identityShapes g cfg₁ ++ (identityShapes g cfg₂ ++ identityShapes g cfg₃)) = _
      rw [projectionShapes_eq g cfgS cfg₀, identityShapes_eq g cfg₁, identityShapes_eq g cfg₂,
        identityShapes_eq g cfg₃] <;> rfl
    | rfl

end Group

/-- The stem owns the batch-free stem state (definitional). -/
theorem stemShapes_eq (B : Nat) (hB : 0 < B) (cfg : StemConfig) :
    stemShapes B hB cfg = stemStateShapes :=
  rfl

/-- The head owns the batch-free head state (definitional). -/
theorem headShapes_eq (B : Nat) (cfg : HeadConfig) :
    headShapes B cfg = headStateShapes :=
  rfl

/-- Group one at the actual `geometry₁`. -/
theorem group₁Shapes_eq (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    group₁Shapes B hB cfg = groupStateShapes 16 32 64 :=
  groupShapes_eq (geometry₁ B hB) (cfg.shortcuts 0) (cfg.blocks 0) (cfg.blocks 1)
    (cfg.blocks 2) (cfg.blocks 3)

/-- Group two at the actual `geometry₂`. -/
theorem group₂Shapes_eq (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    group₂Shapes B hB cfg = groupStateShapes 64 64 128 :=
  groupShapes_eq (geometry₂ B hB) (cfg.shortcuts 1) (cfg.blocks 4) (cfg.blocks 5)
    (cfg.blocks 6) (cfg.blocks 7)

/-- Group three at the actual `geometry₃`. -/
theorem group₃Shapes_eq (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    group₃Shapes B hB cfg = groupStateShapes 128 128 256 :=
  groupShapes_eq (geometry₃ B hB) (cfg.shortcuts 2) (cfg.blocks 8) (cfg.blocks 9)
    (cfg.blocks 10) (cfg.blocks 11)

/-- The actual classifier state list is the batch-free list, composed from the
five component equations in reference order. -/
theorem classifierShapes_eq (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) :
    classifierShapes B hB cfg = batchFreeShapes := by
  first
    | show stemShapes B hB cfg.stem ++
          (group₁Shapes B hB cfg ++
            (group₂Shapes B hB cfg ++ (group₃Shapes B hB cfg ++ headShapes B cfg.head))) = _
      rw [stemShapes_eq B hB cfg.stem, group₁Shapes_eq B hB cfg, group₂Shapes_eq B hB cfg,
        group₃Shapes_eq B hB cfg, headShapes_eq B cfg.head] <;> rfl
    | rfl

/-- **Batch independence at a fixed configuration.** For positive batch sizes
`B` and `B'`, the classifier's state shape list is the same list, entry by
entry and in order. -/
theorem classifierShapes_batch_eq (B B' : Nat) (hB : 0 < B) (hB' : 0 < B')
    (cfg : ClassifierConfig) :
    classifierShapes B hB cfg = classifierShapes B' hB' cfg :=
  (classifierShapes_eq B hB cfg).trans (classifierShapes_eq B' hB' cfg).symm

/-! ### Packs and typed positions along an equality of shape lists -/

section General

variable {α : Type} [TorchLean.Storage α]

/-- A typed position read in an equal context: the same position number and
the same shape. -/
def castIdx {Γ Γ' : List Shape} {s : Shape} (hΓ : Γ = Γ') (index : Idx Γ s) : Idx Γ' s :=
  ⟨Fin.cast (congrArg List.length hΓ) index.i, by
    subst hΓ
    first
      | exact index.h
      | simpa using index.h⟩

/-- `castIdx` keeps the position number. -/
@[simp] theorem castIdx_val {Γ Γ' : List Shape} {s : Shape} (hΓ : Γ = Γ') (index : Idx Γ s) :
    (castIdx hΓ index).i.val = index.i.val :=
  rfl

@[simp] theorem castIdx_rfl {Γ : List Shape} {s : Shape} (index : Idx Γ s) :
    castIdx rfl index = index :=
  Proofs.Idx.ext (Fin.ext rfl)

theorem castIdx_castIdx {Γ₁ Γ₂ Γ₃ : List Shape} {s : Shape} (h₁ : Γ₁ = Γ₂) (h₂ : Γ₂ = Γ₃)
    (index : Idx Γ₁ s) :
    castIdx h₂ (castIdx h₁ index) = castIdx (h₁.trans h₂) index :=
  Proofs.Idx.ext (Fin.ext rfl)

theorem castIdx_symm {Γ Γ' : List Shape} {s : Shape} (hΓ : Γ = Γ') (index : Idx Γ s) :
    castIdx hΓ.symm (castIdx hΓ index) = index :=
  Proofs.Idx.ext (Fin.ext rfl)

/-- The library's pack cast keeps the tensor at every typed position. -/
theorem getIdx_cast {Γ Γ' : List Shape} {s : Shape} (hΓ : Γ = Γ')
    (xs : TorchLean.TensorPack α Γ) (index : Idx Γ s) :
    getIdx (TorchLean.TensorPack.cast hΓ xs) (castIdx hΓ index) = getIdx xs index := by
  subst hΓ
  first
    | rfl
    | (cases index; rfl)

/-- Positional form, with the library's untyped `TensorPack.get`: entry `i`
of the cast pack is entry `i` of the original pack. -/
theorem get_cast_heq {Γ Γ' : List Shape} (hΓ : Γ = Γ') (xs : TorchLean.TensorPack α Γ)
    (i : Fin Γ.length) :
    HEq ((TorchLean.TensorPack.cast hΓ xs).get (Fin.cast (congrArg List.length hΓ) i))
      (xs.get i) := by
  subst hΓ
  exact HEq.rfl

/-- The cast pack is heterogeneously equal to the original pack. -/
theorem pack_cast_heq {Γ Γ' : List Shape} (hΓ : Γ = Γ') (xs : TorchLean.TensorPack α Γ) :
    HEq (TorchLean.TensorPack.cast hΓ xs) xs := by
  subst hΓ
  exact HEq.rfl

/-- A pack that agrees with `xs` at every cast typed position is the cast of
`xs` (library `TensorPack.ext_getIdx`). -/
theorem eq_cast_of_getIdx {Γ Γ' : List Shape} (hΓ : Γ = Γ') (xs : TorchLean.TensorPack α Γ)
    (ys : TorchLean.TensorPack α Γ')
    (agree : ∀ {s : Shape} (index : Idx Γ s), getIdx ys (castIdx hΓ index) = getIdx xs index) :
    ys = TorchLean.TensorPack.cast hΓ xs := by
  subst hΓ
  apply TorchLean.TensorPack.ext_getIdx
  intro s index
  exact (congrArg (getIdx ys) (castIdx_rfl index)).symm.trans (agree index)

end General

/-! ### The classifier state transport -/

section Transport

variable {α : Type} [TorchLean.Storage α] {B : Nat} {hB : 0 < B} {cfg : ClassifierConfig}

/-- **The canonical transport.** One supplied state pack at batch size `B`,
read as the state pack at batch size `B'`, at the same configuration. It is
the library's `TensorPack.cast` along `classifierShapes_batch_eq`: no tensor
is changed, moved, dropped or replaced. -/
def transport (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) :
    TorchLean.TensorPack α (classifierShapes B' hB' cfg) :=
  TorchLean.TensorPack.cast (classifierShapes_batch_eq B B' hB hB' cfg) state

/-- The same typed state position at batch size `B'`. -/
def transportIdx (B' : Nat) (hB' : 0 < B') {s : Shape}
    (index : Idx (classifierShapes B hB cfg) s) : Idx (classifierShapes B' hB' cfg) s :=
  castIdx (classifierShapes_batch_eq B B' hB hB' cfg) index

/-- The transported index has the same position number. -/
@[simp] theorem transportIdx_val (B' : Nat) (hB' : 0 < B') {s : Shape}
    (index : Idx (classifierShapes B hB cfg) s) :
    (transportIdx B' hB' index).i.val = index.i.val :=
  rfl

/-- **Per-position preservation.** At every typed state position, the
transported pack holds the original tensor. -/
theorem getIdx_transport (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) {s : Shape}
    (index : Idx (classifierShapes B hB cfg) s) :
    getIdx (transport B' hB' state) (transportIdx B' hB' index) = getIdx state index :=
  getIdx_cast (classifierShapes_batch_eq B B' hB hB' cfg) state index

/-- Positional form: entry `i` of the transported pack is entry `i` of the
supplied pack. -/
theorem get_transport_heq (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg))
    (i : Fin (classifierShapes B hB cfg).length) :
    HEq ((transport B' hB' state).get
        (Fin.cast (congrArg List.length (classifierShapes_batch_eq B B' hB hB' cfg)) i))
      (state.get i) :=
  get_cast_heq (classifierShapes_batch_eq B B' hB hB' cfg) state i

/-- The transported pack is heterogeneously equal to the supplied pack. -/
theorem transport_heq (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) :
    HEq (transport B' hB' state) state :=
  pack_cast_heq (classifierShapes_batch_eq B B' hB hB' cfg) state

/-- **Uniqueness.** A pack at batch size `B'` that holds the supplied tensor
at every transported typed position is the transport. -/
theorem transport_unique (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg))
    (candidate : TorchLean.TensorPack α (classifierShapes B' hB' cfg))
    (agree : ∀ {s : Shape} (index : Idx (classifierShapes B hB cfg) s),
      getIdx candidate (transportIdx B' hB' index) = getIdx state index) :
    candidate = transport B' hB' state :=
  eq_cast_of_getIdx (classifierShapes_batch_eq B B' hB hB' cfg) state candidate agree

/-- **Identity.** Transport to the same batch size returns the supplied pack. -/
@[simp] theorem transport_self (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) :
    transport B hB state = state :=
  TorchLean.TensorPack.cast_rfl state

/-- **Composition.** Two transports are one transport. -/
@[simp] theorem transport_transport (B' : Nat) (hB' : 0 < B') (B'' : Nat) (hB'' : 0 < B'')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) :
    transport B'' hB'' (transport B' hB' state) = transport B'' hB'' state :=
  TorchLean.TensorPack.cast_cast (classifierShapes_batch_eq B B' hB hB' cfg)
    (classifierShapes_batch_eq B' B'' hB' hB'' cfg) state

/-- **Round trip.** Transport to `B'` and back returns the supplied pack. -/
@[simp] theorem transport_symm (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) :
    transport B hB (transport B' hB' state) = state :=
  TorchLean.TensorPack.cast_symm (classifierShapes_batch_eq B B' hB hB' cfg) state

/-- Index identity. -/
@[simp] theorem transportIdx_self {s : Shape} (index : Idx (classifierShapes B hB cfg) s) :
    transportIdx B hB index = index :=
  Proofs.Idx.ext (Fin.ext rfl)

/-- Index composition. -/
theorem transportIdx_transportIdx (B' : Nat) (hB' : 0 < B') (B'' : Nat) (hB'' : 0 < B'')
    {s : Shape} (index : Idx (classifierShapes B hB cfg) s) :
    transportIdx B'' hB'' (transportIdx B' hB' index) = transportIdx B'' hB'' index :=
  Proofs.Idx.ext (Fin.ext rfl)

/-- Index round trip. -/
@[simp] theorem transportIdx_symm (B' : Nat) (hB' : 0 < B') {s : Shape}
    (index : Idx (classifierShapes B hB cfg) s) :
    transportIdx B hB (transportIdx B' hB' index) = index :=
  Proofs.Idx.ext (Fin.ext rfl)

end Transport

/-- The transport as an equivalence between the state types at two positive
batch sizes. -/
def transportEquiv {α : Type} [TorchLean.Storage α] (B : Nat) (hB : 0 < B) (B' : Nat)
    (hB' : 0 < B') (cfg : ClassifierConfig) :
    TorchLean.TensorPack α (classifierShapes B hB cfg) ≃
      TorchLean.TensorPack α (classifierShapes B' hB' cfg) where
  toFun := transport B' hB'
  invFun := transport B hB
  left_inv := fun state => transport_symm B' hB' state
  right_inv := fun state => transport_symm B hB state

/-! ### Positions named in the batch-free list -/

/-- A position of the batch-free list, as a typed position of the batch-`B`
state. -/
def stateIdx (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) {s : Shape}
    (index : Idx batchFreeShapes s) : Idx (classifierShapes B hB cfg) s :=
  castIdx (classifierShapes_eq B hB cfg).symm index

@[simp] theorem stateIdx_val (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) {s : Shape}
    (index : Idx batchFreeShapes s) :
    (stateIdx B hB cfg index).i.val = index.i.val :=
  rfl

/-- Every typed position of the batch-`B` state is named by the batch-free
list. -/
theorem stateIdx_toBatchFree (B : Nat) (hB : 0 < B) (cfg : ClassifierConfig) {s : Shape}
    (index : Idx (classifierShapes B hB cfg) s) :
    stateIdx B hB cfg (castIdx (classifierShapes_eq B hB cfg) index) = index :=
  Proofs.Idx.ext (Fin.ext rfl)

/-- Transport maps a named position to the same named position. -/
theorem transportIdx_stateIdx (B : Nat) (hB : 0 < B) (B' : Nat) (hB' : 0 < B')
    (cfg : ClassifierConfig) {s : Shape} (index : Idx batchFreeShapes s) :
    transportIdx B' hB' (stateIdx B hB cfg index) = stateIdx B' hB' cfg index :=
  Proofs.Idx.ext (Fin.ext rfl)

/-- **The checkpoint at every batch size.** At each position of the batch-free
list, the state supplied to batch size `B'` holds the checkpoint's tensor from
batch size `B`. -/
theorem getIdx_transport_stateIdx {α : Type} [TorchLean.Storage α] {B : Nat} {hB : 0 < B}
    {cfg : ClassifierConfig} (B' : Nat) (hB' : 0 < B')
    (state : TorchLean.TensorPack α (classifierShapes B hB cfg)) {s : Shape}
    (index : Idx batchFreeShapes s) :
    getIdx (transport B' hB' state) (stateIdx B' hB' cfg index) =
      getIdx state (stateIdx B hB cfg index) :=
  (congrArg (getIdx (transport B' hB' state))
      (transportIdx_stateIdx B hB B' hB' cfg index)).symm.trans
    (getIdx_transport B' hB' state (stateIdx B hB cfg index))

end ModernClassifierStateTransport
