import ModernShakeShortcut
import NN.Spec.Core.Context.Real
import NN.Verification.Builtin.SpecEval

/-!
Checks for `ModernShakeShortcut` at the retained downsampling geometry: input
`[2, 64, 32, 32]`, stride two, `halfC = 64`, output `[2, 128, 16, 16]`.

The following are check values, not an experiment protocol:

- batch size 2;
- seeds 0 and 1;
- the library's uniform scheme;
- momentum 0.1;
- epsilon `1e-5`.
-/

namespace ModernShakeShortcutChecks

open Spec TorchLean TorchLean.Tensor
open ModernShakeShortcut

/-! ### Identity -/

/-- The identity shortcut's actual `Seq.forwardState` returns its input
reference unchanged. It appends no node and records no observer, in either
mode. It has no reference checks, so it cannot fail. -/
theorem identity_construction (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) :
    Runtime.Autograd.TypedGraph.GraphM.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := [[2, 64, 32, 32]])
          (identity [2, 64, 32, 32]) mode .nil
          ({ id := 0 } : Runtime.Autograd.TypedGraph.GraphM.Var [2, 64, 32, 32])) =
      .ok ({ id := 0 }, Runtime.Autograd.TypedGraph.GraphM.empty) :=
  rfl

/-! ### Projection geometry -/

/-- A filled two-axis natural-number grid reads out as the shape `[n, n]`.
The conversion is the library's `Tensor.to_shape_full`
(`NN/Tensor/Conversion.lean:289-295`), then `Shape.ofList (List.replicate 2 n)`
by definition. -/
theorem full_grid_shape (n : Nat) : (Tensor.full [2] n).to Shape = [n, n] := by
  first
    | (rw [TorchLean.Tensor.to_shape_full] <;> rfl)
    | rfl

/-- The library-typed spatial input is `[32, 32]`. -/
theorem size32 : (Tensor.full [2] 32).to Shape = [32, 32] := by
  first
    | exact full_grid_shape 32
    | rfl

/-- 1×1 pooling at stride two takes 32x32 to 16x16. -/
theorem pooled_32_stride2 :
    pooledSpatial (Tensor.full [2] 32) 2 = Tensor.full [2] 16 := by
  apply Tensor.ext_vector
  intro i
  simp [pooledSpatial, Spec.poolOutSpatialPad, Spec.poolOutDim, kernel1, pad0,
    ModernShakeConvolution.strideOf, Spec.Shape.slidingWindowOutDim]

/-- Wrong-stride discrimination: unit stride keeps 32x32. -/
theorem pooled_32_stride1 :
    pooledSpatial (Tensor.full [2] 32) 1 = Tensor.full [2] 32 := by
  apply Tensor.ext_vector
  intro i
  simp [pooledSpatial, Spec.poolOutSpatialPad, Spec.poolOutDim, kernel1, pad0,
    ModernShakeConvolution.strideOf, Spec.Shape.slidingWindowOutDim]

theorem out_32_stride2 : outSpatial (Tensor.full [2] 32) 2 = Tensor.full [2] 16 := by
  rw [outSpatial_eq, pooled_32_stride2]

/-- Normalization positivity for the concrete geometry. -/
theorem wf_proj : (projShape 2 64 (Tensor.full [2] 32) 2).wellFormed := by
  show (Shape.dim 2 (Shape.dim (64 + 64)
    ((outSpatial (Tensor.full [2] 32) 2).to Shape))).wellFormed
  rw [out_32_stride2, full_grid_shape]
  first
    | exact ⟨by decide, by decide, by decide, by decide, trivial⟩
    | exact Spec.Shape.wellFormed_of_size_pos (by decide)
    | simp [Spec.Shape.wellFormed]

/-- The concrete projection shortcut: 64 → 2 × 64 channels, 32x32 → 16x16. -/
def projection32 :
    Runtime.Autograd.Model.Layers.Seq (inShape 2 64 (Tensor.full [2] 32))
      (projShape 2 64 (Tensor.full [2] 32) 2) :=
  projection 2 64 64 32 32 (by decide) (by decide) (Tensor.full [2] 32) size32 2 0 1
    (.uniform (-0.1) 0.1) (.uniform (-0.1) 0.1) 0.1 1e-5 wf_proj

/-- Output geometry: `[2, 64, 32, 32]` in, `[2, 128, 16, 16]` out. -/
theorem projection32_shapes :
    inShape 2 64 (Tensor.full [2] 32) = [2, 64, 32, 32] ∧
    projShape 2 64 (Tensor.full [2] 32) 2 = [2, 128, 16, 16] := by
  constructor
  · exact shapeBridge 2 64 (Tensor.full [2] 32) 32 32 size32
  · show Shape.dim 2 (Shape.dim (64 + 64)
      ((outSpatial (Tensor.full [2] 32) 2).to Shape)) = [2, 128, 16, 16]
    rw [out_32_stride2, full_grid_shape] <;> rfl

/-- Concrete state order: two 1×1 projections `[64, 64, 1, 1]` with their
biases, path one first, then batch normalization over 128 channels. -/
theorem projection32_stateShapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes projection32 =
      [[64, 64, 1, 1], [64], [64, 64, 1, 1], [64],
        [128], [128], [128], [128], []] := by
  unfold projection32
  rw [projection_stateShapes]
  have hk : kernel1.to Shape = [1, 1] := by
    first
      | exact full_grid_shape 1
      | rfl
  rw [hk] <;> rfl

/-- Gradient flags of the concrete shortcut, from the general theorem. -/
theorem projection32_requiresGrad :
    Runtime.Autograd.Model.Layers.Seq.requiresGrad projection32 =
      #[true, true, true, true, true, true, false, false, false] :=
  projection_requiresGrad _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

/-! ### Forward construction: invalid reference -/

/-- Consecutive typed graph references `start, start + 1, …`, one per listed
shape. -/
def stateRefs : (ss : List Shape) → Nat →
    Runtime.Autograd.Torch.RefList Runtime.Autograd.TypedGraph.GraphM.Var ss
  | [], _ => .nil
  | _ :: ss, start => .cons { id := start } (stateRefs ss (start + 1))

/-- Graph inputs: the shortcut's nine state tensors (ids 0–8), then the input
(id 9). -/
abbrev Γp : List Shape :=
  Runtime.Autograd.Model.Layers.Seq.stateShapes projection32 ++
    [inShape 2 64 (Tensor.full [2] 32)]

/-- Invalid input reference: id 99. Construction returns the index-check
error rather than a successful result. -/
theorem projection32_invalid_input (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) :
    Runtime.Autograd.TypedGraph.GraphM.run
        (ModernShakeBranches.runBranch (α := α) (Δ := Δ) (Γ := Γp) projection32 mode
          (stateRefs _ 0)
          ({ id := 99 } : Runtime.Autograd.TypedGraph.GraphM.Var
            (inShape 2 64 (Tensor.full [2] 32)))) =
      .error "typed GraphM: invalid id=99 for ctxLen=10" := by
  cases mode <;> rfl

/-! ### Shift direction, evaluated by the library's pure spec interpreter

`NN.Verification.Builtin.SpecM` is `Except String`. Its library `Ops` instance
(`NN/Verification/Builtin/SpecEval.lean:47-97`) interprets references as
tensors, and evaluates the same specification functions that the typed-graph
nodes store:

- `swapAdjacentAxes` for swaps;
- `Spec.sliceRangeSpec` for slicing;
- `concatAxisSpec .scalar` for concatenation;
- the given tensor for constants.

Exact reals are used. This says nothing about native backend execution. -/

/-- A 2x2 input `[[a, b], [c, d]]`, with batch and channel
one. -/
def input2 (a b c d : ℝ) : Tensor ℝ [1, 1, 2, 2] :=
  Tensor.dim fun _ => Tensor.dim fun _ => Tensor.dim fun i => Tensor.dim fun j =>
    Tensor.scalar
      (if i.val = 0 then (if j.val = 0 then a else b) else (if j.val = 0 then c else d))

/-- The actual `shiftRightDown`, run by the spec interpreter. -/
noncomputable def shifted2 (a b c d : ℝ) : Except String (Tensor ℝ [1, 1, 2, 2]) :=
  shiftRightDown (m := NN.Verification.Builtin.SpecM) (α := ℝ) 1 1 2 2
    (by decide) (by decide) (input2 a b c d)

/-- An axis-zero slice of a tensor with leading extent `n`, read at an output coordinate
with leading index `i`, reads the source at leading index `start + i` and the same trailing
coordinate. This is the library's `sliceAxisRangeSpec_apply` at axis zero, with the read
shape written `.dim count rest`; the library states it as
`Shape.replaceAxis (.dim n rest) 0 count`, which is definitionally the same shape. As in the
library read lemmas, the coordinate is a variable. -/
theorem sliceAxisRangeSpec_zero_apply {α : Type} [TorchLean.Storage α] {n : Nat}
    {rest : Spec.Shape} (tensor : TorchLean.Tensor α (.dim n rest))
    [Spec.Shape.AxisInBounds 0 (.dim n rest)] (start count : Nat)
    (hRange : start + count ≤ Spec.Shape.axisSize (.dim n rest) 0)
    (coordinate : TorchLean.Tensor.Internal.Coord (Spec.Shape.dim count rest)) :
    TorchLean.Tensor.Internal.Rep.get (s := Spec.Shape.dim count rest)
        (TorchLean.Tensor.sliceAxisRangeSpec 0 tensor start count hRange) coordinate =
      tensor (⟨start + coordinate.1.val,
        Nat.lt_of_lt_of_le (Nat.add_lt_add_left coordinate.1.isLt start) hRange⟩,
        coordinate.2) :=
  TorchLean.Tensor.sliceAxisRangeSpec_apply 0 tensor start count hRange coordinate

/-- Direction check. The output of `[[a, b], [c, d]]` is `[[0, 0], [0, a]]`,
read in row-major order. A left/up shift would give `[[d, 0], [0, 0]]`, which
is a different result on this fixture whenever `a ≠ 0` or `d ≠ 0`. -/
theorem shift_direction (a b c d : ℝ) :
    (shifted2 a b c d).map (fun t =>
      [t (0, 0, 0, 0, PUnit.unit), t (0, 0, 0, 1, PUnit.unit),
        t (0, 0, 1, 0, PUnit.unit), t (0, 0, 1, 1, PUnit.unit)]) =
      .ok [0, 0, 0, a] := by
  simp [shifted2, shiftRightDown, shiftDown, shiftRight, input2, TorchLean.Tensor.dim,
    TorchLean.Tensor.scalar, TorchLean.Tensor.zeros, TorchLean.Tensor.full,
    pure, Except.pure, bind, Except.bind, Except.map,
    Runtime.Autograd.Torch.Ops.swapAdjacentAtDepth, Runtime.Autograd.Torch.Ops.slice,
    Runtime.Autograd.Torch.Ops.const, Runtime.Autograd.Torch.Ops.concat,
    TorchLean.Tensor.swapAdjacentAxes_apply,
    TorchLean.Tensor.Internal.swapAdjacentAxesCoordinate,
    Spec.sliceRangeSpec, TorchLean.Tensor.sliceAxisRangeCoordinate,
    TorchLean.Tensor.concatAxisSpec, TorchLean.Tensor.Internal.Rep.concatenateAxis,
    TorchLean.Tensor.Internal.Rep.castShape, TorchLean.Tensor.Internal.Coord.appendEquiv,
    Spec.Shape.toList, sliceAxisRangeSpec_zero_apply]

/-! ### Shape transport of typed references -/

/-- Casting a typed-graph reference along a shape equality keeps its id. This
is used to remove the shift's shape-bridge casts before evaluation. -/
theorem cast_ref {α Δ : Type} [Storage α] [Context α] {Γ : List Shape} {s t : Shape}
    (h : s = t)
    (v : Runtime.Autograd.Torch.Ref
      (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ) (α := α) s) :
    (h ▸ v : Runtime.Autograd.Torch.Ref
      (m := Runtime.Autograd.TypedGraph.GraphM.MWith α Δ Γ) (α := α) t) =
      ({ id := v.id } : Runtime.Autograd.TypedGraph.GraphM.Var t) := by
  subst h
  rfl

end ModernShakeShortcutChecks
