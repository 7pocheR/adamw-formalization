import ModernClassifierEvaluation
import ModernShakeClassifierChecks
import NN.Runtime.Autograd.Model.Loss
import NN.Proofs.Autograd.Runtime.ShapeErasure

/-!
The designated Shake-Shake classifier composed with its concrete training loss, and the stored
reverse of that composite, at FloatLib's software binary32
(`ModernClassifierEvaluation.Binary32`).

**Graph inputs.** `objectiveInputs B hB cfg` is every classifier state tensor, in the reference
order of `ModernShakeClassifier.classifierShapes`, then the image batch `[B, 3, 32, 32]`, then
the targets `[B, 10]`. This is the input order of the library's objective constructor
`Seq.Objective.fromLoss` (`stateShapes ++ [σ, τ]`). `objectiveInputPack` builds the pack with the
library's `TensorPack.append` and `TensorPack.pair`. `objectiveBuild` passes the state
references `refsFrom … 0` (ids `0, …, n - 1`), `imageRef` (id `n`) and `targetRef` (id `n + 1`),
where `n` is the number of state tensors; `objectiveInputs_image` and `objectiveInputs_target`
show that these two ids name the image and target slots.

**Targets.** `oneHotTargets labels` is computed from supplied labels `Fin B → Fin 10`; no soft
target is accepted. Row `i` is `oneHotRow (labels i)`; its class `c` holds the binary32
interchange word `0x3F800000` (`binary32One`) when `c = labels i` and `0x00000000`
(`binary32Zero`) otherwise (`oneHotTargets_entry`).

**Program.** `objectiveProgram` runs the unchanged `ModernShakeClassifier.shakeClassifier` in
`.train` mode with the supplied configuration and block selection, then `objectiveLoss`, the
library's `TorchLean.Loss.oneHotCrossEntropy` over `[B, 10]` with class axis `1` and
`reduction := .mean`, interpreted by the library's `GraphM` `Ops` instance. Unfolding the
library definitions, the loss records, in order:

1. `F.logSoftmax 1`: axis `1` is already innermost for rank two
   (`moveAxisToInnermostSwaps 2 1 = []`), so only one `logSoftmaxLast` node is recorded;
2. `mul targets logp`, target operand first;
3. `scale _ (-1)`;
4. `F.mean`: `sum` over all entries, then `scale _ (1 / (meanDenominator [B, 10] : Binary32))`;
   for `B > 0` the denominator is `B * 10` (`meanDenominator_scores`), cast once by the
   configured context and inverted by binary32 division;
5. `scale _ (axisSize [B, 10] 1 : Binary32)`, the class count `10`.

The scalar is therefore `((Σ (-1) * (t * logp)) * (1 / ↑(10 B))) * ↑10` in binary32, with the
library's summation order inside `sum`. It is not computed as a per-row sum divided by `B`.

**Selections and environment.** Every block selector and the environment value are supplied
by the caller. No coefficient, distribution, draw schedule or historical setting is chosen here.
The Shake nodes keep their prescribed reverse, which reads `beta`; nothing here asserts that it is
the derivative of their forward map.

**Execution.** `lossAndDirections` runs `objectiveBuild`. On success `objectiveBuilt` converts the
builder's output reference with `GraphM.mkIdx`, calls `compileChecked` on the built graph with
the inputs and the environment, reads the loss from the compiled context at the converted index,
executes `Compiled.backwardDenseFrom` with `objectiveSeed` (the library's `TensorPack.single`
placing the binary32 scalar one at the loss index and the library's zero elsewhere), recovers the
state-shaped prefix of that shape-erased reverse with the library's
`TensorPack.ofShapeErasedArray (shapes := classifierShapes …)`, the recovery used by the library
trainer, and finally masks it with `classifierRequiresGrad`.

**Masking.** `retainTrainable` transcribes the library's flag handling: the size check and
message of `Module.Objective.create`, then the positional selection of the library trainer's
local `retainTrainable` (`Tensor.zeros` for a `false` flag), with flags consumed by position as
in `ParamList.ofPackWithRequiresGrad`. It is a pure transcription of those IO-local definitions,
not a proof of equality with them. Both the unmasked `reverseDirections` and the masked
`directions` are returned.

**Observers.** In `.train` the library's `Seq.forwardState` registers a `GraphM.BufferUpdate`
closure for each layer that declares buffer updates and does not update them in its own forward.
A result (`ObjectiveResult B hB cfg Δ`, the classifier specialization of the list-indexed
`ObjectiveRecord`) keeps the builder's final state (`ObjectiveRecord.graph`;
`ObjectiveResult.observers`) and the compiled execution: `compiled.inputs`, the supplied state,
images and targets, and
`compiled.context`, the recorded values that the library trainer's observer lookup reads. No
observer is executed and no buffer is updated here; a registered closure is not an update.

**Failures.** `ObjectiveFailure` names the stage: builder, output index, checked compilation,
state-shaped recovery or flag count. Each carries the original message; the last two cannot
occur after a successful compilation of the classifier (`recoverLeading_compiled` here, and the
flag-count theorem `ModernShakeClassifierChecks.classifier_flags_size` used in the checks).

**Proved here.** Definitional equations for the input order, the target entries, the seed and
every stage, and their converse (`objectiveBuilt_ok`); from the library's
`compileChecked_context`, `compileChecked_backwardDenseFrom`, `toShapeErasedArray_cast` and
`ofShapeErasedArray_toShapeErasedArray_prefix`: the returned loss is the loss entry of the pure
graph evaluation, and the returned unmasked directions are the leading state block of the
library's dense reverse `GraphData.backpropAllCtx` (`lossAndDirections_success`).

**Not established.** Success of the builder, of `compileChecked` or of any numerical step;
finiteness of the loss or directions; agreement of the binary32 software arithmetic with native
or GPU execution; that the stored reverse is a derivative of the forward map; execution or effect
of any observer; any optimizer application; that this computation is a complete training step;
dataset, batching or label provenance; and any historical observation.
-/

namespace ModernClassifierObjective

open Spec TorchLean
open Proofs (Idx getIdx)
open Runtime.Autograd.TypedGraph
open ModernClassifierEvaluation (Binary32)

/-! ### Binary32 target words -/

/-- Binary32 one: the interchange word `0x3F800000` (sign zero, biased exponent 127, fraction
zero). -/
def binary32One : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x3F800000

/-- Binary32 positive zero: the interchange word `0x00000000`. -/
def binary32Zero : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x00000000

/-! ### One-hot targets from supplied labels -/

/-- The one-hot row of one label: `binary32One` at the label's class, `binary32Zero` at every
other class. -/
def oneHotRow (label : Fin 10) : TorchLean.Tensor Binary32 [10] :=
  TorchLean.Tensor.dim fun (c : Fin 10) =>
    TorchLean.Tensor.scalar (if c = label then binary32One else binary32Zero)

/-- The targets of a batch: row `i` is the one-hot row of `labels i`. -/
def oneHotTargets {B : Nat} (labels : Fin B → Fin 10) : TorchLean.Tensor Binary32 [B, 10] :=
  TorchLean.Tensor.dim fun (i : Fin B) => oneHotRow (labels i)

/-- Class `c` of a one-hot row. -/
theorem oneHotRow_entry (label c : Fin 10) :
    (TorchLean.Tensor.unstack (oneHotRow label) c).item =
      if c = label then binary32One else binary32Zero := by
  simp only [oneHotRow, TorchLean.Tensor.unstack_dim, TorchLean.Tensor.item_scalar]

/-- Row `i` of the targets is the one-hot row of the label of example `i`. -/
theorem oneHotTargets_row {B : Nat} (labels : Fin B → Fin 10) (i : Fin B) :
    TorchLean.Tensor.unstack (oneHotTargets labels) i = oneHotRow (labels i) := by
  first
    | exact TorchLean.Tensor.unstack_dim _ i
    | simp only [oneHotTargets, TorchLean.Tensor.unstack_dim]

/-- Entry `(i, c)` of the targets is one exactly at the class of the label of example `i`. -/
theorem oneHotTargets_entry {B : Nat} (labels : Fin B → Fin 10) (i : Fin B) (c : Fin 10) :
    (TorchLean.Tensor.unstack (TorchLean.Tensor.unstack (oneHotTargets labels) i) c).item =
      if c = labels i then binary32One else binary32Zero := by
  rw [oneHotTargets_row]
  exact oneHotRow_entry (labels i) c

/-! ### Graph inputs and their order -/

/-- The image batch `[B, 3, 32, 32]`, as typed by the classifier. -/
abbrev imageShape (B : Nat) : Shape :=
  ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32

/-- Graph inputs: every classifier state tensor in reference order, then the image batch, then
the one-hot targets. -/
abbrev objectiveInputs (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    List Shape :=
  ModernShakeClassifier.classifierShapes B hB cfg ++ [imageShape B, [B, 10]]

/-- The library's pack concatenation: the state tensors in order, then the image, then the
target. -/
def stateImageTarget {α : Type} [TorchLean.Storage α] {ss : List Shape} {s t : Shape}
    (state : TorchLean.TensorPack α ss) (image : TorchLean.Tensor α s)
    (target : TorchLean.Tensor α t) : TorchLean.TensorPack α (ss ++ [s, t]) :=
  TorchLean.TensorPack.append (ss₁ := ss) (ss₂ := [s, t]) state
    (TorchLean.TensorPack.pair image target)

/-- The objective's input pack: supplied state, supplied images, one-hot targets of the supplied
labels. -/
def objectiveInputPack (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10) :
    TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg) :=
  stateImageTarget state images (oneHotTargets labels)

/-- The pack splits into exactly the supplied state and the image-target pair, in that order. -/
theorem stateImageTarget_split {α : Type} [TorchLean.Storage α] {ss : List Shape} {s t : Shape}
    (state : TorchLean.TensorPack α ss) (image : TorchLean.Tensor α s)
    (target : TorchLean.Tensor α t) :
    TorchLean.TensorPack.split (ss₁ := ss) (ss₂ := [s, t])
        (stateImageTarget state image target) =
      (state, TorchLean.TensorPack.pair image target) :=
  TorchLean.TensorPack.split_append state (TorchLean.TensorPack.pair image target)

/-- The objective's inputs: the supplied state, then the images, then the one-hot targets of the
supplied labels. -/
theorem objectiveInputPack_split (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10) :
    TorchLean.TensorPack.split (ss₁ := ModernShakeClassifier.classifierShapes B hB cfg)
        (ss₂ := [imageShape B, [B, 10]]) (objectiveInputPack B hB cfg state images labels) =
      (state, .cons images (.cons (oneHotTargets labels) .nil)) :=
  stateImageTarget_split state images (oneHotTargets labels)

/-- The image reference: id `n`, the first position after the `n` state tensors. -/
def imageRef (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    GraphM.Var (imageShape B) :=
  { id := (ModernShakeClassifier.classifierShapes B hB cfg).length }

/-- The target reference: id `n + 1`, the position after the image batch. -/
def targetRef (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    GraphM.Var [B, 10] :=
  { id := (ModernShakeClassifier.classifierShapes B hB cfg).length + 1 }

/-- The two entries appended after a list sit at its length and at its length plus one. -/
theorem getElem?_append_pair {β : Type} (l : List β) (a b : β) :
    (l ++ [a, b])[l.length]? = some a ∧ (l ++ [a, b])[l.length + 1]? = some b := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x xs ih =>
      first
        | exact ih
        | simpa using ih

/-- The image reference names the image slot of the inputs. -/
theorem objectiveInputs_image (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    (objectiveInputs B hB cfg)[(imageRef B hB cfg).id]? = some (imageShape B) :=
  (getElem?_append_pair (ModernShakeClassifier.classifierShapes B hB cfg) (imageShape B)
    [B, 10]).1

/-- The target reference names the target slot of the inputs. -/
theorem objectiveInputs_target (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    (objectiveInputs B hB cfg)[(targetRef B hB cfg).id]? = some [B, 10] :=
  (getElem?_append_pair (ModernShakeClassifier.classifierShapes B hB cfg) (imageShape B)
    [B, 10]).2

/-! ### The loss and the objective builder -/

/-- The class axis `1` lies inside the rank-two score shape `[B, 10]`. -/
instance classAxisInBounds (B : Nat) : Spec.Shape.AxisInBounds 1 [B, 10] :=
  Spec.Shape.AxisInBounds.ofRank
    (by
      first
        | exact Nat.lt_succ_self 1
        | simp [Spec.Shape.rank])

/-- The library's one-hot cross entropy over `[B, 10]`, class axis `1`, mean reduction, in the
typed-graph builder. The arguments are the scores and the one-hot targets, in that order. -/
def objectiveLoss {Δ : Type} {Γ : List Shape} {B : Nat} (scores targets : GraphM.Var [B, 10]) :
    GraphM.MWith Binary32 Δ Γ (GraphM.Var Shape.scalar) :=
  TorchLean.Loss.oneHotCrossEntropy (m := GraphM.MWith Binary32 Δ Γ) (α := Binary32)
    (s := [B, 10]) 1 scores targets (reduction := TorchLean.Loss.Reduction.mean)

/-- The classifier in `.train` mode with the supplied configuration and selection, then the loss
on its scores and the supplied target reference. -/
def objectiveProgram {Δ : Type} {Γ : List Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : GraphM.Var (imageShape B)) (targets : GraphM.Var [B, 10]) :
    GraphM.MWith Binary32 Δ Γ (GraphM.Var Shape.scalar) := do
  let scores ← ModernShakeClassifier.shakeClassifier (α := Binary32) (Δ := Δ) (Γ := Γ) B hB cfg
    Runtime.Autograd.Model.Layers.Mode.train sel ps images
  objectiveLoss (Δ := Δ) (Γ := Γ) scores targets

/-- Exact state-threaded decomposition: the classifier from the given state, then the loss from
the state the classifier leaves. -/
theorem objectiveProgram_run {Δ : Type} {Γ : List Shape} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : GraphM.Var (imageShape B)) (targets : GraphM.Var [B, 10])
    (state : GraphM.StateWith Binary32 Δ Γ) :
    StateT.run (objectiveProgram (Δ := Δ) (Γ := Γ) B hB cfg sel ps images targets) state =
      Except.bind
        (StateT.run (ModernShakeClassifier.shakeClassifier (α := Binary32) (Δ := Δ) (Γ := Γ)
          B hB cfg Runtime.Autograd.Model.Layers.Mode.train sel ps images) state)
        (fun p => StateT.run (objectiveLoss (Δ := Δ) (Γ := Γ) p.1 targets) p.2) := by
  rfl

/-- The designated builder run: state references `0, …, n - 1`, the image reference `n` and the
target reference `n + 1`, from the empty builder state. -/
def objectiveBuild {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) :
    Runtime.Autograd.Result
      (GraphM.Var Shape.scalar × GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg)) :=
  GraphM.run (objectiveProgram (Δ := Δ) (Γ := objectiveInputs B hB cfg) B hB cfg sel
    (ModernShakeClassifier.refsFrom (ModernShakeClassifier.classifierShapes B hB cfg) 0)
    (imageRef B hB cfg) (targetRef B hB cfg))

/-- For a positive batch the mean denominator over `[B, 10]` is `B * 10`. -/
theorem meanDenominator_scores (B : Nat) (hB : 0 < B) :
    TorchLean.Tensor.meanDenominator [B, 10] = B * 10 := by
  have hsize : Spec.Shape.size [B, 10] = B * 10 := by
    first
      | show B * (10 * 1) = B * 10
        rfl
      | simp [Spec.Shape.size]
  rw [TorchLean.Tensor.meanDenominator_of_size_pos (s := [B, 10]) (by rw [hsize]; omega)]
  exact hsize

/-! ### Seed -/

/-- The seed pack: the binary32 scalar one at the loss index, the library's zero tensor at every
other position (the library's `TensorPack.single`). -/
def objectiveSeed {Γ : List Shape} (lossIndex : Idx Γ Shape.scalar) :
    TorchLean.TensorPack Binary32 Γ :=
  Proofs.Autograd.Algebra.TensorPack.single lossIndex (TorchLean.Tensor.scalar binary32One)

/-- The seed is one at the loss index (library `Contributions.lookup_single`). -/
theorem objectiveSeed_at {Γ : List Shape} (lossIndex : Idx Γ Shape.scalar) :
    getIdx (objectiveSeed lossIndex) lossIndex = TorchLean.Tensor.scalar binary32One := by
  have same := congrArg
    (fun lookup : Proofs.Autograd.Algebra.TensorLookup Binary32 Γ => lookup.read lossIndex)
    (Proofs.Autograd.Algebra.Contributions.lookup_single lossIndex
      (TorchLean.Tensor.scalar binary32One))
  simp only [Proofs.Autograd.Algebra.TensorLookup.read_ofPack,
    Proofs.Autograd.Algebra.TensorLookup.read_set_self] at same
  exact same

/-- The seed is the library's zero tensor at every other position. -/
theorem objectiveSeed_other {Γ : List Shape} {s : Shape} (lossIndex : Idx Γ Shape.scalar)
    (other : Idx Γ s) (different : lossIndex.i.val ≠ other.i.val) :
    getIdx (objectiveSeed lossIndex) other = TorchLean.Tensor.zeros s := by
  have same := congrArg
    (fun lookup : Proofs.Autograd.Algebra.TensorLookup Binary32 Γ => lookup.read other)
    (Proofs.Autograd.Algebra.Contributions.lookup_single lossIndex
      (TorchLean.Tensor.scalar binary32One))
  simp only [Proofs.Autograd.Algebra.TensorLookup.read_ofPack,
    Proofs.Autograd.Algebra.TensorLookup.read_set_other _ _ _ _ different] at same
  exact same

/-! ### State-shaped recovery -/

/-- The library's recovery of a typed leading block from a shape-erased array, starting at entry
zero. Later entries are ignored. -/
def recoverLeading {α : Type} [TorchLean.Storage α] (leading : List Shape)
    (erased : Array (Spec.SomeTensor α)) : Except String (TorchLean.TensorPack α leading) :=
  TorchLean.TensorPack.ofShapeErasedArray erased (shapes := leading)

/-- The leading block of a pack over `(leading ++ rest) ++ ss`. -/
def leadingBlock {α : Type} [TorchLean.Storage α] (leading rest : List Shape) {ss : List Shape}
    (context : TorchLean.TensorPack α ((leading ++ rest) ++ ss)) :
    TorchLean.TensorPack α leading :=
  (TorchLean.TensorPack.split (ss₁ := leading) (ss₂ := rest ++ ss)
    (TorchLean.TensorPack.cast (List.append_assoc leading rest ss) context)).1

/-- Recovering the leading block of an erased pack succeeds with exactly that block (library
`toShapeErasedArray_cast` and `ofShapeErasedArray_toShapeErasedArray_prefix`). -/
theorem recoverLeading_toShapeErasedArray {α : Type} [TorchLean.Storage α]
    (leading rest : List Shape) {ss : List Shape}
    (context : TorchLean.TensorPack α ((leading ++ rest) ++ ss)) :
    recoverLeading leading (TorchLean.TensorPack.toShapeErasedArray context) =
      .ok (leadingBlock leading rest context) := by
  have h := TorchLean.TensorPack.ofShapeErasedArray_toShapeErasedArray_prefix (left := leading)
    (right := rest ++ ss) (TorchLean.TensorPack.cast (List.append_assoc leading rest ss) context)
  rw [TorchLean.TensorPack.toShapeErasedArray_cast] at h
  exact h

/-- After a successful checked compilation, the recovery of the state-shaped prefix of the stored
reverse succeeds with the leading state block of the library's dense reverse
`GraphData.backpropAllCtx` (library `compileChecked_backwardDenseFrom`). -/
theorem recoverLeading_compiled (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
      graph.nodeShapes)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env = .ok compiled)
    (seed : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg ++ graph.nodeShapes)) :
    recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
        (compiled.backwardDenseFrom seed) =
      .ok (leadingBlock (ModernShakeClassifier.classifierShapes B hB cfg) [imageShape B, [B, 10]]
        (Proofs.Autograd.Algebra.GraphData.backpropAllCtx graph.data inputs env seed)) := by
  rw [Runtime.Autograd.TypedGraph.compileChecked_backwardDenseFrom graph.data inputs env compiled
    checked seed]
  exact recoverLeading_toShapeErasedArray (ModernShakeClassifier.classifierShapes B hB cfg)
    [imageShape B, [B, 10]]
    (Proofs.Autograd.Algebra.GraphData.backpropAllCtx graph.data inputs env seed)

/-! ### Flag masking -/

/-- Positional masking: the entry at position `index + k` keeps its direction when flag
`index + k` is `true` and becomes the library's `Tensor.zeros` otherwise. -/
def maskByFlags {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool) :
    {ss : List Shape} → Nat → TorchLean.TensorPack α ss → TorchLean.TensorPack α ss
  | [], _, .nil => .nil
  | shape :: _, index, .cons direction rest =>
      .cons (if flags[index]? = some true then direction else TorchLean.Tensor.zeros shape)
        (maskByFlags flags (index + 1) rest)

theorem maskByFlags_nil {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool)
    (index : Nat) :
    maskByFlags flags index (TorchLean.TensorPack.nil (α := α)) = .nil :=
  rfl

theorem maskByFlags_cons {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool)
    {shape : Shape} {ss : List Shape} (index : Nat) (direction : TorchLean.Tensor α shape)
    (rest : TorchLean.TensorPack α ss) :
    maskByFlags flags index (.cons direction rest) =
      .cons (if flags[index]? = some true then direction else TorchLean.Tensor.zeros shape)
        (maskByFlags flags (index + 1) rest) :=
  rfl

/-- The library's flag handling, transcribed: the flag count must equal the number of state
tensors (message of `Module.Objective.create`); then positional masking. -/
def retainTrainable {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool)
    {ss : List Shape} (directions : TorchLean.TensorPack α ss) :
    Except String (TorchLean.TensorPack α ss) :=
  if flags.size = ss.length then
    .ok (maskByFlags flags 0 directions)
  else
    .error s!"objective: expected {ss.length} requiresGrad flags, got {flags.size}"

theorem retainTrainable_of_size {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool)
    {ss : List Shape} (directions : TorchLean.TensorPack α ss)
    (hsize : flags.size = ss.length) :
    retainTrainable flags directions = .ok (maskByFlags flags 0 directions) := by
  rw [retainTrainable, if_pos hsize]

theorem retainTrainable_of_size_ne {α : Type} [TorchLean.Storage α] [Zero α]
    (flags : Array Bool) {ss : List Shape} (directions : TorchLean.TensorPack α ss)
    (hsize : flags.size ≠ ss.length) :
    retainTrainable flags directions =
      .error s!"objective: expected {ss.length} requiresGrad flags, got {flags.size}" := by
  rw [retainTrainable, if_neg hsize]

/-- A successful masking had one flag per state tensor and is the positional mask. -/
theorem retainTrainable_ok {α : Type} [TorchLean.Storage α] [Zero α] (flags : Array Bool)
    {ss : List Shape} (directions masked : TorchLean.TensorPack α ss)
    (h : retainTrainable flags directions = .ok masked) :
    flags.size = ss.length ∧ masked = maskByFlags flags 0 directions := by
  by_cases hsize : flags.size = ss.length
  · rw [retainTrainable_of_size flags directions hsize] at h
    exact ⟨hsize, (Except.ok.inj h).symm⟩
  · rw [retainTrainable_of_size_ne flags directions hsize] at h
    cases h

/-! ### The computation -/

/-- A failure, by stage, with the original message. -/
inductive ObjectiveFailure where
  /-- The classifier-and-loss builder failed. -/
  | builder (message : String)
  /-- `GraphM.mkIdx` rejected the builder's scalar output reference. -/
  | outputIndex (message : String)
  /-- Checked compilation of the built graph failed. -/
  | execution (message : String)
  /-- The state-shaped prefix of the stored reverse could not be recovered. -/
  | directions (message : String)
  /-- The flag count differs from the number of state tensors. -/
  | flags (message : String)
  deriving DecidableEq, Repr

/-- A successful result over graph inputs `Γ` and state shapes `stateShapes`. `graph` is the
builder's final state, including its registered observers; `compiled` holds the supplied inputs,
the saved reverse programs and the recorded context of the one checked compilation. The record is
indexed by the two shape lists rather than by the classifier configuration, so its declaration
does not mention the concrete classifier shape lists; `ObjectiveResult` is its exact classifier
specialization. -/
structure ObjectiveRecord (Δ : Type) (Γ stateShapes : List Shape) where
  /-- The builder's final state: graph data and registered training-mode observers. -/
  graph : GraphM.StateWith Binary32 Δ Γ
  /-- The converted index of the builder's scalar output reference. -/
  lossIndex : Idx (Γ ++ graph.nodeShapes) Shape.scalar
  /-- The checked compilation of `graph.data` on the inputs and environment. -/
  compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ graph.nodeShapes
  /-- The loss read from the recorded context at `lossIndex`. -/
  loss : TorchLean.Tensor Binary32 Shape.scalar
  /-- The state-shaped prefix of the stored reverse, before flag masking. -/
  reverseDirections : TorchLean.TensorPack Binary32 stateShapes
  /-- The same directions with every `false`-flag position replaced by zeros. -/
  directions : TorchLean.TensorPack Binary32 stateShapes

/-- The classifier's result: inputs `objectiveInputs B hB cfg` (state, images, targets) and
state shapes `classifierShapes B hB cfg`. Field access and structure-instance notation reach
`ObjectiveRecord` through this reducible abbreviation. -/
abbrev ObjectiveResult (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (Δ : Type) : Type :=
  ObjectiveRecord Δ (objectiveInputs B hB cfg) (ModernShakeClassifier.classifierShapes B hB cfg)

/-- The training-mode buffer observers registered by the builder, in registration order. They
are retained unexecuted. -/
def ObjectiveResult.observers {B : Nat} {hB : 0 < B}
    {cfg : ModernShakeClassifier.ClassifierConfig} {Δ : Type}
    (result : ObjectiveResult B hB cfg Δ) : Array (GraphM.BufferUpdate Binary32) :=
  result.graph.bufferUpdates

/-- Everything after a successful builder run: convert the scalar output reference, call
`compileChecked` once, read the loss, run the stored reverse seeded with one, recover the
state-shaped prefix and mask it. -/
def objectiveBuilt (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    {Δ : Type} (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ) :
    Except ObjectiveFailure (ObjectiveResult B hB cfg Δ) :=
  match GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output with
  | .error message => .error (.outputIndex message)
  | .ok lossIndex =>
      match Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env with
      | .error message => .error (.execution message)
      | .ok compiled =>
          match recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
              (compiled.backwardDenseFrom (objectiveSeed lossIndex)) with
          | .error message => .error (.directions message)
          | .ok reverseDirections =>
              match retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
                  reverseDirections with
              | .error message => .error (.flags message)
              | .ok directions =>
                  .ok
                    { graph := graph
                      lossIndex := lossIndex
                      compiled := compiled
                      loss := getIdx compiled.context.toPack lossIndex
                      reverseDirections := reverseDirections
                      directions := directions }

/-- The loss and state-shaped reverse directions of the designated classifier objective on one
supplied batch. This is not a training step: no optimizer is applied, no observer is executed
and no state is updated. -/
def lossAndDirections {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10) :
    Except ObjectiveFailure (ObjectiveResult B hB cfg Δ) :=
  match objectiveBuild B hB cfg sel with
  | .error message => .error (.builder message)
  | .ok (output, graph) =>
      objectiveBuilt B hB cfg graph output (objectiveInputPack B hB cfg state images labels) env

/-! ### Library facts about checked compilation -/

/-- A successful checked compilation retains exactly the supplied inputs. -/
theorem compileChecked_inputs {α Δ : Type} [TorchLean.Storage α] {Γ ss : List Shape}
    (graph : Proofs.Autograd.Algebra.GraphData α Δ Γ ss) (inputs : TorchLean.TensorPack α Γ)
    (data : Δ) (compiled : Runtime.Autograd.TypedGraph.Compiled α Γ ss)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph inputs data = .ok compiled) :
    compiled.inputs = inputs := by
  cases outcome : Proofs.Autograd.Algebra.SavedGraph.lowerChecked graph inputs data with
  | error message =>
      simp [Runtime.Autograd.TypedGraph.compileChecked, outcome, Except.map] at checked
  | ok result =>
      simp only [Runtime.Autograd.TypedGraph.compileChecked, outcome, Except.map,
        Except.ok.injEq] at checked
      subst compiled
      rfl

/-- The typed read of a compiled context is the library trainer's constant-time lookup
(`TensorContext.lookup_toPack`). -/
theorem contextRead_eq_lookup {α : Type} [TorchLean.Storage α] {Γ ss : List Shape} {s : Shape}
    (compiled : Runtime.Autograd.TypedGraph.Compiled α Γ ss) (index : Idx (Γ ++ ss) s) :
    getIdx compiled.context.toPack index = compiled.context.lookup.read index := by
  have same := congrArg
    (fun lookup : Proofs.Autograd.Algebra.TensorLookup α (Γ ++ ss) => lookup.read index)
    (Proofs.Autograd.Algebra.TensorContext.lookup_toPack compiled.context)
  exact same

/-! ### Stages after the builder run -/

theorem objectiveBuilt_index_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (message : String)
    (failed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .error message) :
    objectiveBuilt B hB cfg graph output inputs env = .error (.outputIndex message) := by
  first
    | (unfold objectiveBuilt; rw [failed]; try rfl; done)
    | (simp only [objectiveBuilt, failed]; done)

theorem objectiveBuilt_execution_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
    (message : String)
    (indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .ok lossIndex)
    (failed : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env =
      .error message) :
    objectiveBuilt B hB cfg graph output inputs env = .error (.execution message) := by
  first
    | (unfold objectiveBuilt; rw [indexed, failed]; try rfl; done)
    | (simp only [objectiveBuilt, indexed, failed]; done)

theorem objectiveBuilt_directions_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
      graph.nodeShapes)
    (message : String)
    (indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .ok lossIndex)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env = .ok compiled)
    (failed : recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
      (compiled.backwardDenseFrom (objectiveSeed lossIndex)) = .error message) :
    objectiveBuilt B hB cfg graph output inputs env = .error (.directions message) := by
  first
    | simp only [objectiveBuilt, indexed, checked, failed]
      done
    | unfold objectiveBuilt
      rw [indexed, checked]
      dsimp only
      rw [failed]
      try rfl
      done

theorem objectiveBuilt_flags_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
      graph.nodeShapes)
    (reverseDirections : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (message : String)
    (indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .ok lossIndex)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env = .ok compiled)
    (recovered : recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
      (compiled.backwardDenseFrom (objectiveSeed lossIndex)) = .ok reverseDirections)
    (failed : retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      reverseDirections = .error message) :
    objectiveBuilt B hB cfg graph output inputs env = .error (.flags message) := by
  first
    | simp only [objectiveBuilt, indexed, checked, recovered, failed]
      done
    | unfold objectiveBuilt
      rw [indexed, checked]
      dsimp only
      rw [recovered]
      dsimp only
      rw [failed]
      try rfl
      done

/-- Success: every stage succeeds, and the result keeps the builder's state, the converted
index, the compiled execution, the loss read from its context and both direction packs. -/
theorem objectiveBuilt_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
      graph.nodeShapes)
    (reverseDirections directions : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output =
      .ok lossIndex)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env = .ok compiled)
    (recovered : recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
      (compiled.backwardDenseFrom (objectiveSeed lossIndex)) = .ok reverseDirections)
    (masked : retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      reverseDirections = .ok directions) :
    objectiveBuilt B hB cfg graph output inputs env =
      .ok
        { graph := graph
          lossIndex := lossIndex
          compiled := compiled
          loss := getIdx compiled.context.toPack lossIndex
          reverseDirections := reverseDirections
          directions := directions } := by
  first
    | simp only [objectiveBuilt, indexed, checked, recovered, masked]
      done
    | unfold objectiveBuilt
      rw [indexed, checked]
      dsimp only
      rw [recovered]
      dsimp only
      rw [masked]
      try rfl
      done

/-- Converse: a successful result arises only from successful index conversion, compilation,
recovery and masking, and it is the record built from them. -/
theorem objectiveBuilt_ok (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (output : GraphM.Var Shape.scalar)
    (inputs : TorchLean.TensorPack Binary32 (objectiveInputs B hB cfg)) (env : Δ)
    (result : ObjectiveResult B hB cfg Δ)
    (success : objectiveBuilt B hB cfg graph output inputs env = .ok result) :
    ∃ (lossIndex : Idx (objectiveInputs B hB cfg ++ graph.nodeShapes) Shape.scalar)
      (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 (objectiveInputs B hB cfg)
        graph.nodeShapes)
      (reverseDirections directions : TorchLean.TensorPack Binary32
        (ModernShakeClassifier.classifierShapes B hB cfg)),
      GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output = .ok lossIndex ∧
      Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env = .ok compiled ∧
      recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
          (compiled.backwardDenseFrom (objectiveSeed lossIndex)) = .ok reverseDirections ∧
      retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
          reverseDirections = .ok directions ∧
      result =
        { graph := graph
          lossIndex := lossIndex
          compiled := compiled
          loss := getIdx compiled.context.toPack lossIndex
          reverseDirections := reverseDirections
          directions := directions } := by
  cases indexed : GraphM.mkIdx (Γ := objectiveInputs B hB cfg) graph.nodeShapes output with
  | error message =>
      rw [objectiveBuilt_index_error B hB cfg graph output inputs env message indexed] at success
      cases success
  | ok lossIndex =>
      cases checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs env with
      | error message =>
          rw [objectiveBuilt_execution_error B hB cfg graph output inputs env lossIndex message
            indexed checked] at success
          cases success
      | ok compiled =>
          cases recovered : recoverLeading (ModernShakeClassifier.classifierShapes B hB cfg)
              (compiled.backwardDenseFrom (objectiveSeed lossIndex)) with
          | error message =>
              rw [objectiveBuilt_directions_error B hB cfg graph output inputs env lossIndex
                compiled message indexed checked recovered] at success
              cases success
          | ok reverseDirections =>
              cases masked : retainTrainable
                  (ModernShakeClassifier.classifierRequiresGrad B hB cfg) reverseDirections with
              | error message =>
                  rw [objectiveBuilt_flags_error B hB cfg graph output inputs env lossIndex
                    compiled reverseDirections message indexed checked recovered masked]
                    at success
                  cases success
              | ok directions =>
                  rw [objectiveBuilt_success B hB cfg graph output inputs env lossIndex compiled
                    reverseDirections directions indexed checked recovered masked] at success
                  exact ⟨lossIndex, compiled, reverseDirections, directions,
                    (by first | exact indexed | rfl), (by first | exact checked | rfl),
                    recovered, masked, (Except.ok.inj success).symm⟩

/-! ### The designated computation -/

theorem lossAndDirections_builder_error {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (message : String) (failed : objectiveBuild B hB cfg sel = .error message) :
    lossAndDirections B hB cfg sel env state images labels = .error (.builder message) := by
  first
    | (unfold lossAndDirections; rw [failed]; try rfl; done)
    | (simp only [lossAndDirections, failed]; done)

theorem lossAndDirections_of_build {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (output : GraphM.Var Shape.scalar)
    (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg))
    (built : objectiveBuild B hB cfg sel = .ok (output, graph)) :
    lossAndDirections B hB cfg sel env state images labels =
      objectiveBuilt B hB cfg graph output (objectiveInputPack B hB cfg state images labels)
        env := by
  first
    | (unfold lossAndDirections; rw [built]; try rfl; done)
    | (simp only [lossAndDirections, built]; done)

/-- On success: the result's graph is the builder's own state; its index, compilation and both
direction packs come from the stages above; the loss is the loss entry of the pure evaluation of
the built graph on the supplied inputs (library `compileChecked_context`); the stored reverse is
the erased dense reverse of that graph seeded at the loss (library
`compileChecked_backwardDenseFrom`); and the unmasked directions are its leading state block. -/
theorem lossAndDirections_success {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (result : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok result) :
    ∃ output : GraphM.Var Shape.scalar,
      objectiveBuild B hB cfg sel = .ok (output, result.graph) ∧
      GraphM.mkIdx (Γ := objectiveInputs B hB cfg) result.graph.nodeShapes output =
        .ok result.lossIndex ∧
      Runtime.Autograd.TypedGraph.compileChecked result.graph.data
          (objectiveInputPack B hB cfg state images labels) env = .ok result.compiled ∧
      result.compiled.inputs = objectiveInputPack B hB cfg state images labels ∧
      result.loss = getIdx result.compiled.context.toPack result.lossIndex ∧
      result.loss =
        getIdx (Proofs.Autograd.Algebra.GraphData.eval result.graph.data
          (objectiveInputPack B hB cfg state images labels) env) result.lossIndex ∧
      result.compiled.backwardDenseFrom (objectiveSeed result.lossIndex) =
        TorchLean.TensorPack.toShapeErasedArray
          (Proofs.Autograd.Algebra.GraphData.backpropAllCtx result.graph.data
            (objectiveInputPack B hB cfg state images labels) env
            (objectiveSeed result.lossIndex)) ∧
      result.reverseDirections =
        leadingBlock (ModernShakeClassifier.classifierShapes B hB cfg) [imageShape B, [B, 10]]
          (Proofs.Autograd.Algebra.GraphData.backpropAllCtx result.graph.data
            (objectiveInputPack B hB cfg state images labels) env
            (objectiveSeed result.lossIndex)) ∧
      retainTrainable (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
          result.reverseDirections = .ok result.directions := by
  -- Case on a fresh name for the builder result, so that the goal keeps its own
  -- `objectiveBuild B hB cfg sel` and `built` proves the first conjunct as stated.
  obtain ⟨buildResult, built⟩ : ∃ buildResult, objectiveBuild B hB cfg sel = buildResult :=
    ⟨_, rfl⟩
  cases buildResult with
  | error message =>
      rw [lossAndDirections_builder_error B hB cfg sel env state images labels message built]
        at success
      cases success
  | ok pair =>
      obtain ⟨output, graph⟩ := pair
      rw [lossAndDirections_of_build B hB cfg sel env state images labels output graph built]
        at success
      obtain ⟨lossIndex, compiled, reverseDirections, directions, indexed, checked, recovered,
        masked, rfl⟩ := objectiveBuilt_ok B hB cfg graph output _ env result success
      have hrev := recoverLeading_compiled B hB cfg graph _ env compiled checked
        (objectiveSeed lossIndex)
      rw [hrev] at recovered
      refine ⟨output, built, indexed, checked,
        compileChecked_inputs graph.data _ env compiled checked, rfl, ?_,
        Runtime.Autograd.TypedGraph.compileChecked_backwardDenseFrom graph.data _ env compiled
          checked _,
        (Except.ok.inj recovered).symm, masked⟩
      show getIdx compiled.context.toPack lossIndex =
        getIdx (Proofs.Autograd.Algebra.GraphData.eval graph.data
          (objectiveInputPack B hB cfg state images labels) env) lossIndex
      rw [Runtime.Autograd.TypedGraph.compileChecked_context graph.data _ env compiled checked]

/-- On success the retained observers are exactly those registered by the builder run. -/
theorem lossAndDirections_observers {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (result : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok result) :
    ∃ (output : GraphM.Var Shape.scalar)
      (graph : GraphM.StateWith Binary32 Δ (objectiveInputs B hB cfg)),
      objectiveBuild B hB cfg sel = .ok (output, graph) ∧
        result.observers = graph.bufferUpdates := by
  obtain ⟨output, built, _⟩ :=
    lossAndDirections_success B hB cfg sel env state images labels result success
  exact ⟨output, result.graph, built, rfl⟩

end ModernClassifierObjective
