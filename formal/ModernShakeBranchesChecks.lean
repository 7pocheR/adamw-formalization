import ModernShakeBranches
import NN.Runtime.Autograd.Model.Layers.Recurrent
import NN.Spec.Core.Context.Real

/-!
A concrete instance of `ModernShakeBranches.branches`. It uses two existing
`Seq.fromLayer (Layers.linear 1 1)` branches and the library's typed-graph
`Ops` instance.

Graph inputs `Γex = [[1,1],[1],[1,1],[1],[1]]`:

- ids 0 and 1 are the first slice: weight and bias;
- ids 2 and 3 are the second slice: weight and bias;
- id 4 is the common input.

Construction success is derived by evaluating the actual `Seq.forwardState`,
`GraphM.linear` and selected append in both modes. It is never a hypothesis.

The linear layers declare no buffer updates, so the observer array stays
empty. That fact does not test persistent buffer updates or any buffered layer.

Real-valued inputs, where used, are synthetic test values, not measurements.
-/

namespace ModernShakeBranchesChecks

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph
open ModernShakeBranches

noncomputable section

/-- Graph inputs: two weight/bias pairs, then the common input. -/
abbrev Γex : List Shape := [[1, 1], [1], [1, 1], [1], [1]]

/-- First existing branch: the library's linear layer `1 → 1`. -/
def firstBranch : Runtime.Autograd.Model.Layers.Seq [1] [1] :=
  Runtime.Autograd.Model.Layers.Seq.fromLayer
    (Runtime.Autograd.Model.Layers.linear 1 1)

/-- Second existing branch: the same constructor with another initializer seed.
The seed affects only `initState`, which graph building does not read. -/
def secondBranch : Runtime.Autograd.Model.Layers.Seq [1] [1] :=
  Runtime.Autograd.Model.Layers.Seq.fromLayer
    (Runtime.Autograd.Model.Layers.linear 1 1 (weightSeed := 1))

/-- Both branches own two state tensors, computed from the actual layer. -/
theorem state_shapes :
    Runtime.Autograd.Model.Layers.Seq.stateShapes firstBranch = [[1, 1], [1]] ∧
    Runtime.Autograd.Model.Layers.Seq.stateShapes secondBranch = [[1, 1], [1]] :=
  ⟨rfl, rfl⟩

/-- A two-reference state slice: weight id `w`, bias id `b`. -/
def slice (w b : Nat) : Runtime.Autograd.Torch.RefList GraphM.Var [[1, 1], [1]] :=
  .cons ({ id := w } : GraphM.Var [1, 1]) (.cons ({ id := b } : GraphM.Var [1]) .nil)

/-- The concrete source composition on two supplied slices, with input id 4. -/
def builderWith (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1])
    (first second : Runtime.Autograd.Torch.RefList GraphM.Var [[1, 1], [1]]) :
    GraphM.MWith α Δ Γex (GraphM.Var [1]) :=
  branches (Γ := Γex) firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append first second) { id := 4 }

/-- The library split gives the first branch `[0,1]` and the second `[2,3]`. -/
theorem split_slices :
    branchRefs firstBranch secondBranch
        (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3)) =
      (slice 0 1, slice 2 3) :=
  branchRefs_append firstBranch secondBranch (slice 0 1) (slice 2 3)

/-- Returned id, node shapes and observer count of an actual builder run, with
the builder's error retained. -/
def summary {α Δ : Type} [Storage α] {Γ : List Shape} {s : Shape}
    (b : GraphM.MWith α Δ Γ (GraphM.Var s)) :
    Except String (Nat × List Shape × Nat) :=
  Except.map
    (fun result => (result.1.id, result.2.nodeShapes, result.2.bufferUpdates.size))
    (GraphM.run b)

/-- The actual run succeeds in both modes. It returns id 7, has three
intermediate nodes and records no observers. -/
theorem summary_builder (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    summary (builderWith α Δ mode choose (slice 0 1) (slice 2 3)) =
      .ok (7, [[1], [1], [1]], 0) := by
  cases mode <;> rfl

/-- Construction success, derived by evaluating the actual implementations.
The first branch returns id 5 and the second id 6, each from the state actually
produced. The library's checked index conversion turns ids 5 and 6 into
parents at positions 5 and 6. The run appends the selected node on exactly
those parents, returns id 7 and keeps the empty observer array. The final
equation is also obtained from the generic `branches_success`, whose
hypotheses are discharged here by evaluation. -/
theorem construction (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    ∃ (afterFirst afterSecond : GraphM.StateWith α Δ Γex)
      (ix iy : Idx (Γex ++ afterSecond.nodeShapes) [1]),
      StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γex) firstBranch mode
          (slice 0 1) { id := 4 }) GraphM.empty = .ok ({ id := 5 }, afterFirst) ∧
      StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γex) secondBranch mode
          (slice 2 3) { id := 4 }) afterFirst = .ok ({ id := 6 }, afterSecond) ∧
      afterFirst.nodeShapes = [[1]] ∧
      afterSecond.nodeShapes = [[1], [1]] ∧
      afterSecond.bufferUpdates = #[] ∧
      GraphM.mkIdx (Γ := Γex) afterSecond.nodeShapes
        ({ id := 5 } : GraphM.Var [1]) = .ok ix ∧
      GraphM.mkIdx (Γ := Γex) afterSecond.nodeShapes
        ({ id := 6 } : GraphM.Var [1]) = .ok iy ∧
      ix.1.val = 5 ∧ iy.1.val = 6 ∧
      StateT.run (builderWith α Δ mode choose (slice 0 1) (slice 2 3)) GraphM.empty =
        .ok ({ id := 7 },
          { nodeShapes := afterSecond.nodeShapes ++ [[1]]
            data := .snoc afterSecond.data (ModernShakeSelected.node choose ix iy)
            bufferUpdates := afterSecond.bufferUpdates }) := by
  cases mode
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      branches_success (Γ := Γex) firstBranch secondBranch .train choose
        (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3)) { id := 4 }
        GraphM.empty { id := 5 } { id := 6 } _ _ _ _ rfl rfl rfl rfl⟩
  · exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      branches_success (Γ := Γex) firstBranch secondBranch .eval choose
        (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3)) { id := 4 }
        GraphM.empty { id := 5 } { id := 6 } _ _ _ _ rfl rfl rfl rfl⟩

/-- Changed state assignment: swapping the supplied slices still builds
successfully, with the same returned id, shapes and observer count. Ids alone
therefore do not distinguish the assignment. The value check below does. -/
theorem summary_swapped (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    summary (builderWith α Δ mode choose (slice 2 3) (slice 0 1)) =
      .ok (7, [[1], [1], [1]], 0) := by
  cases mode <;> rfl

/-- Invalid reference: weight id 9 lies outside the five graph inputs. The
first branch's actual `GraphM.linear` index check fails with this error. -/
theorem invalid_weight_first_branch (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) :
    StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γex) firstBranch mode
        (slice 9 1) { id := 4 }) GraphM.empty =
      .error "typed GraphM: invalid id=9 for ctxLen=5" := by
  cases mode <;> rfl

/-- The composition returns that first-branch error unchanged; nothing is
appended. -/
theorem invalid_weight (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    StateT.run (builderWith α Δ mode choose (slice 9 1) (slice 2 3)) GraphM.empty =
      .error "typed GraphM: invalid id=9 for ctxLen=5" :=
  branches_first_error firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append (slice 9 1) (slice 2 3)) { id := 4 }
    GraphM.empty _ (invalid_weight_first_branch α Δ mode)

/-- Shape-mismatched reference: id 1 is in range but is a bias of shape `[1]`,
used where the weight shape `[1,1]` is required. The run fails. -/
theorem mismatched_weight (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    ∃ message : String,
      StateT.run (builderWith α Δ mode choose (slice 1 1) (slice 2 3))
        GraphM.empty = .error message := by
  cases mode <;> exact ⟨_, rfl⟩

/-! ### Values read from the actual built graph (synthetic exact reals) -/

/-- Evaluate the graph actually built from the empty state, and read one
variable with the library's checked index conversion. Builder and index errors
are returned, not replaced. -/
def evalVar {α Δ : Type} [Storage α] {Γ : List Shape} {s t : Shape}
    (b : GraphM.MWith α Δ Γ (GraphM.Var s)) (v : GraphM.Var t)
    (inputs : TensorPack α Γ) (env : Δ) : Except String (Tensor α t) :=
  Except.bind (GraphM.run b) fun result =>
    Except.map (fun i => getIdx (GraphData.eval result.2.data inputs env) i)
      (GraphM.mkIdx (Γ := Γ) result.2.nodeShapes v)

/-- Synthetic exact-real inputs: weights `w₁` and `w₂`, zero biases, input 2. -/
def testInputs (w₁ w₂ : ℝ) : TensorPack ℝ Γex :=
  .cons (Tensor.full [1, 1] w₁) (.cons (Tensor.full [1] 0)
    (.cons (Tensor.full [1, 1] w₂) (.cons (Tensor.full [1] 0)
      (.cons (Tensor.full [1] 2) .nil))))

/-- Synthetic selected coefficients: forward `alpha = 1/4`, reverse `beta = 3/4`. -/
def testEnv : ModernShakeGraph.Environment ℝ [1] :=
  ⟨Tensor.full [1] (1 / 4), Tensor.full [1] (3 / 4)⟩

/-- The concrete composition over reals; `id` selects the coefficient pair. -/
abbrev valueBuilder (mode : Runtime.Autograd.Model.Layers.Mode)
    (first second : Runtime.Autograd.Torch.RefList GraphM.Var [[1, 1], [1]]) :
    GraphM.MWith ℝ (ModernShakeGraph.Environment ℝ [1]) Γex (GraphM.Var [1]) :=
  builderWith ℝ (ModernShakeGraph.Environment ℝ [1]) mode id first second

/-- The library's `Spec.linearSpec`, which the `GraphM.linear` node applies, on
weight `w`, zero bias and input 2. -/
abbrev linearOut (w : ℝ) : Tensor ℝ [1] :=
  Spec.linearSpec
    ({ weights := Tensor.full [1, 1] w, bias := Tensor.full [1] 0 } :
      Spec.LinearSpec ℝ 1 1)
    (Tensor.full [1] 2)

/-- Values at ids 5, 6 and 7 of the actual built graph. Each branch output is
the linear node's value on the slice it actually reads. The selected output
applies `alpha` to exactly those two values, in parent order. The proof
evaluates the actual builder and graph; nothing is assumed. -/
theorem built_values (mode : Runtime.Autograd.Model.Layers.Mode) (w₁ w₂ : ℝ) :
    evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 5 } : GraphM.Var [1]) (testInputs w₁ w₂) testEnv =
      .ok (linearOut w₁) ∧
    evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 6 } : GraphM.Var [1]) (testInputs w₁ w₂) testEnv =
      .ok (linearOut w₂) ∧
    evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 7 } : GraphM.Var [1]) (testInputs w₁ w₂) testEnv =
      .ok (ModernShakeOperation.forward testEnv.alpha (linearOut w₁) (linearOut w₂)) := by
  cases mode <;> exact ⟨rfl, rfl, rfl⟩

/-- With the supplied slices swapped, the first branch reads `w₂` and the second
reads `w₁`. -/
theorem built_values_swapped (mode : Runtime.Autograd.Model.Layers.Mode)
    (w₁ w₂ : ℝ) :
    evalVar (valueBuilder mode (slice 2 3) (slice 0 1))
        ({ id := 7 } : GraphM.Var [1]) (testInputs w₁ w₂) testEnv =
      .ok (ModernShakeOperation.forward testEnv.alpha (linearOut w₂) (linearOut w₁)) := by
  cases mode <;> rfl

private theorem finRange_one : List.finRange 1 = [0] := by
  first
    | decide
    | rfl

/-- Coordinate value of the linear spec on the synthetic tensors. -/
theorem linearOut_value (w : ℝ) : Tensor.getScalar (linearOut w) 0 = w * 2 := by
  first
    | simp [linearOut, Spec.linearSpec, matVecMulSpec, addSpec, finRange_one]
      done
    | rw [Tensor.getScalar_eq_apply]
      simp [linearOut, Spec.linearSpec, matVecMulSpec, addSpec, finRange_one,
        TorchLean.Tensor.Internal.Rep.get_ofFn]
      done

/-- Scalar read of the selected forward, through the operation lemma
`ModernShakeOperation.forward_at`. -/
private theorem forward_getScalar (alpha x y : Tensor ℝ [1]) :
    Tensor.getScalar (ModernShakeOperation.forward alpha x y) 0 =
      Tensor.getScalar alpha 0 * Tensor.getScalar x 0 +
        (1 - Tensor.getScalar alpha 0) * Tensor.getScalar y 0 := by
  simp only [Tensor.getScalar_eq_apply]
  exact ModernShakeOperation.forward_at alpha x y (0, PUnit.unit)

/-- Synthetic forward values of the actual built graph, with weights 1 and 3.
The branch outputs are 2 and 6, and the selected output is
`1/4 * 2 + 3/4 * 6 = 5`. Forward-coefficient test: putting `beta = 3/4` in the
forward position would give 3, not 5. -/
theorem forward_values (mode : Runtime.Autograd.Model.Layers.Mode) :
    (evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 5 } : GraphM.Var [1]) (testInputs 1 3) testEnv).map
          (fun t => Tensor.getScalar t 0) = .ok 2 ∧
    (evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 6 } : GraphM.Var [1]) (testInputs 1 3) testEnv).map
          (fun t => Tensor.getScalar t 0) = .ok 6 ∧
    (evalVar (valueBuilder mode (slice 0 1) (slice 2 3))
        ({ id := 7 } : GraphM.Var [1]) (testInputs 1 3) testEnv).map
          (fun t => Tensor.getScalar t 0) = .ok 5 := by
  obtain ⟨h5, h6, h7⟩ := built_values mode 1 3
  refine ⟨?_, ?_, ?_⟩
  · rw [h5]
    simp only [Except.map, linearOut_value]
    norm_num
  · rw [h6]
    simp only [Except.map, linearOut_value]
    norm_num
  · rw [h7]
    simp only [Except.map, forward_getScalar, linearOut_value]
    norm_num [testEnv]

/-- Changed state assignment. Swapping the slices leaves the ids, shapes and
observer count unchanged (`summary_swapped`). The selected output becomes
`1/4 * 6 + 3/4 * 2 = 3` instead of 5. -/
theorem swapped_value (mode : Runtime.Autograd.Model.Layers.Mode) :
    (evalVar (valueBuilder mode (slice 2 3) (slice 0 1))
        ({ id := 7 } : GraphM.Var [1]) (testInputs 1 3) testEnv).map
          (fun t => Tensor.getScalar t 0) = .ok 3 := by
  rw [built_values_swapped mode 1 3]
  simp only [Except.map, forward_getScalar, linearOut_value]
  norm_num [testEnv]

/-- Reverse-coefficient test at the appended node. The built graph's last node
is `ModernShakeSelected.node id ix iy`, with `ix` and `iy` the parents from ids 5
and 6. By `ModernShakeSelected.node_vjp`, its prescribed reverse sends
`beta * seed` to `ix` and `(1 - beta) * seed` to `iy`. For a unit seed these are
`3/4` and `1/4`; `alpha` in that position would give `1/4` first.

This checks the node's local reverse rule. It is not a full backward pass
through the linear nodes. -/
theorem built_reverse_roles (mode : Runtime.Autograd.Model.Layers.Mode) :
    ∃ (afterSecond : GraphM.StateWith ℝ (ModernShakeGraph.Environment ℝ [1]) Γex)
      (ix iy : Idx (Γex ++ afterSecond.nodeShapes) [1]),
      ix.1.val = 5 ∧ iy.1.val = 6 ∧
      StateT.run (valueBuilder mode (slice 0 1) (slice 2 3)) GraphM.empty =
        .ok ({ id := 7 },
          { nodeShapes := afterSecond.nodeShapes ++ [[1]]
            data := .snoc afterSecond.data (ModernShakeSelected.node id ix iy)
            bufferUpdates := afterSecond.bufferUpdates }) ∧
      ∀ ctx : TensorPack ℝ (Γex ++ afterSecond.nodeShapes),
        (ModernShakeSelected.node id ix iy).vjp ctx testEnv (Tensor.full [1] 1) =
          TorchLean.TensorPack.add
            (Proofs.Autograd.Algebra.TensorPack.single ix
              (ModernShakeOperation.branchCotangents testEnv.beta
                (Tensor.full [1] 1)).1)
            (Proofs.Autograd.Algebra.TensorPack.single iy
              (ModernShakeOperation.branchCotangents testEnv.beta
                (Tensor.full [1] 1)).2) := by
  obtain ⟨_, afterSecond, ix, iy, _, _, _, _, _, _, _, hx5, hy6, hrun⟩ :=
    construction ℝ (ModernShakeGraph.Environment ℝ [1]) mode id
  exact ⟨afterSecond, ix, iy, hx5, hy6, hrun,
    fun ctx => ModernShakeSelected.node_vjp id ix iy ctx testEnv (Tensor.full [1] 1)⟩

/-- The selected reverse contributions for a unit seed, with the forward
coefficient's value in the same position for comparison. -/
theorem reverse_values :
    Tensor.getScalar (ModernShakeOperation.branchCotangents testEnv.beta
      (Tensor.full [1] 1)).1 0 = 3 / 4 ∧
    Tensor.getScalar (ModernShakeOperation.branchCotangents testEnv.beta
      (Tensor.full [1] 1)).2 0 = 1 / 4 ∧
    Tensor.getScalar (ModernShakeOperation.branchCotangents testEnv.alpha
      (Tensor.full [1] 1)).1 0 = 1 / 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Tensor.getScalar_eq_apply,
      (ModernShakeOperation.branchCotangents_at testEnv.beta (Tensor.full [1] 1)
        (0, PUnit.unit)).1]
    norm_num [testEnv]
  · rw [Tensor.getScalar_eq_apply,
      (ModernShakeOperation.branchCotangents_at testEnv.beta (Tensor.full [1] 1)
        (0, PUnit.unit)).2]
    norm_num [testEnv]
  · rw [Tensor.getScalar_eq_apply,
      (ModernShakeOperation.branchCotangents_at testEnv.alpha (Tensor.full [1] 1)
        (0, PUnit.unit)).1]
    norm_num [testEnv]

end

end ModernShakeBranchesChecks
