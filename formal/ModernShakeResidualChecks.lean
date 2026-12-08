import ModernShakeResidual
import ModernShakeBranchesChecks

/-!
Concrete instances of `ModernShakeResidual.residual`. They reuse the fixtures
of `ModernShakeBranchesChecks`: two `Seq.fromLayer (Layers.linear 1 1)`
branches, slices `[0,1]` and `[2,3]`, input id 4, `evalVar`, `testInputs`,
`testEnv` and `linearOut`.

- The primary skip is the library's identity sequence `Seq.id [1]`. This is the
  historical skip when input and output planes agree.
- The changed-skip case uses a linear projection skip with its own slice
  `[5,6]`. That is not the historical shifted or downsampling shortcut.
- The observer regression uses a small diagnostic layer that declares an
  update callback. It is not a designated layer.

Construction and values are derived by evaluating the actual builders and the
graph they produce. No successful forward call or intended output is a
hypothesis. Real numbers are synthetic exact test values, not measurements.
-/

namespace ModernShakeResidualChecks

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph
open ModernShakeBranches ModernShakeResidual ModernShakeBranchesChecks

noncomputable section

/-- The identity skip: the library's empty sequential model. -/
def identitySkip : Runtime.Autograd.Model.Layers.Seq [1] [1] :=
  Runtime.Autograd.Model.Layers.Seq.id [1]

/-- The residual block on the branch fixture. The skip block is empty and the
branch slices are `first` and `second`; every path reads input id 4. -/
def identityBuilder (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1])
    (first second : Runtime.Autograd.Torch.RefList GraphM.Var [[1, 1], [1]]) :
    GraphM.MWith α Δ Γex (GraphM.Var [1]) :=
  residual (Γ := Γex) identitySkip firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append
      (Runtime.Autograd.Torch.RefList.nil :
        Runtime.Autograd.Torch.RefList GraphM.Var [])
      (Runtime.Autograd.Torch.RefList.append first second)) { id := 4 }

/-- Context position 4 (the input, which is the identity skip's output), after
the fixture's three nodes. -/
def skipParent : Idx (Γex ++ [[1], [1], [1]]) [1] := ⟨⟨4, by decide⟩, rfl⟩

/-- Context position 7 (the selected two-branch output). -/
def shakeParent : Idx (Γex ++ [[1], [1], [1]]) [1] := ⟨⟨7, by decide⟩, rfl⟩

/-- The actual run succeeds in both modes. It returns id 8, has four
intermediate nodes and records no observers. -/
theorem identity_summary (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    summary (identityBuilder α Δ mode choose (slice 0 1) (slice 2 3)) =
      .ok (8, [[1], [1], [1], [1]], 0) := by
  cases mode <;> rfl

/-- Construction, without assuming success.

- The branch part reuses the fixture theorem `construction`.
- The identity skip, the parent checks and the final step are evaluated.
- The generic `residual_success` assembles them.

The appended node is the library's addition. Its first parent is position 4,
the identity skip's output, and its second is position 7, the selected
output.

- Its forward is `addSpec` of those two parents.
- Its reverse, as furnished by `residual_success`, sends the seed `δ` to both
  parents.

This is the addition node's local rule only. It is not a full reverse sweep or
a derivative of the Shake node. -/
theorem identity_construction (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    ∃ (data : GraphData α Δ Γex [[1], [1], [1]])
      (node : NodeData α Δ (Γex ++ [[1], [1], [1]]) [1]),
      StateT.run (builderWith α Δ mode choose (slice 0 1) (slice 2 3)) GraphM.empty =
        .ok ({ id := 7 },
          { nodeShapes := [[1], [1], [1]], data := data, bufferUpdates := #[] }) ∧
      StateT.run (identityBuilder α Δ mode choose (slice 0 1) (slice 2 3))
          GraphM.empty =
        .ok ({ id := 8 },
          { nodeShapes := [[1], [1], [1], [1]]
            data := .snoc data node
            bufferUpdates := #[] }) ∧
      GraphM.mkIdx (Γ := Γex) [[1], [1], [1]] ({ id := 4 } : GraphM.Var [1]) =
        .ok skipParent ∧
      GraphM.mkIdx (Γ := Γex) [[1], [1], [1]] ({ id := 7 } : GraphM.Var [1]) =
        .ok shakeParent ∧
      (∀ (ctx : TensorPack α (Γex ++ [[1], [1], [1]])) (d : Δ),
        node.forward ctx d =
          addSpec (getIdx ctx skipParent) (getIdx ctx shakeParent)) ∧
      (∀ (ctx : TensorPack α (Γex ++ [[1], [1], [1]])) (d : Δ) (δ : Tensor α [1]),
        node.vjp ctx d δ =
          TorchLean.TensorPack.add
            (Proofs.Autograd.Algebra.TensorPack.single skipParent δ)
            (Proofs.Autograd.Algebra.TensorPack.single shakeParent δ)) := by
  obtain ⟨_, afterSecond, ix, iy, _, _, _, hshapes, hbuf, _, _, _, _, hbranches⟩ :=
    construction α Δ mode choose
  cases afterSecond with
  | mk ss g updates =>
      change ss = [[1], [1]] at hshapes
      change updates = #[] at hbuf
      subst hshapes
      subst hbuf
      obtain ⟨node, hrun, hforward, hreverse⟩ :=
        residual_success identitySkip firstBranch secondBranch mode choose
          (Runtime.Autograd.Torch.RefList.append
            (Runtime.Autograd.Torch.RefList.nil :
              Runtime.Autograd.Torch.RefList GraphM.Var [])
            (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3)))
          { id := 4 } GraphM.empty { id := 4 } GraphM.empty { id := 7 }
          { nodeShapes := [[1], [1], [1]]
            data := .snoc g (ModernShakeSelected.node choose ix iy)
            bufferUpdates := #[] }
          skipParent shakeParent rfl hbranches rfl rfl
      exact ⟨.snoc g (ModernShakeSelected.node choose ix iy), node,
        hbranches, hrun, rfl, rfl, hforward, hreverse⟩

/-! ### Values of the actual built graph (synthetic exact reals) -/

/-- The identity residual over reals; `id` selects the coefficient pair. -/
abbrev identityValueBuilder (mode : Runtime.Autograd.Model.Layers.Mode) :
    GraphM.MWith ℝ (ModernShakeGraph.Environment ℝ [1]) Γex (GraphM.Var [1]) :=
  identityBuilder ℝ (ModernShakeGraph.Environment ℝ [1]) mode id
    (slice 0 1) (slice 2 3)

/-- The value at id 8 of the actual built graph is the skip value (the input)
plus the selected value, in that operand order. That is the literal modern
association. -/
theorem identity_built_value (mode : Runtime.Autograd.Model.Layers.Mode)
    (w₁ w₂ : ℝ) :
    evalVar (identityValueBuilder mode) ({ id := 8 } : GraphM.Var [1])
        (testInputs w₁ w₂) testEnv =
      .ok (addSpec (Tensor.full [1] 2)
        (ModernShakeOperation.forward testEnv.alpha (linearOut w₁) (linearOut w₂))) := by
  cases mode <;> rfl

/-- The fixture graph's selected value as a scalar. It is taken from
`forward_values` and `built_values` in `ModernShakeBranchesChecks`, not
reproved. -/
theorem shake_scalar :
    Tensor.getScalar
      (ModernShakeOperation.forward testEnv.alpha (linearOut 1) (linearOut 3)) 0 = 5 := by
  have h := (forward_values .eval).2.2
  rw [(built_values .eval 1 3).2.2] at h
  first
    | exact Except.ok.inj h
    | simp only [Except.map, Except.ok.injEq] at h
      exact h

private theorem getScalar_addSpec (a b : Tensor ℝ [1]) :
    Tensor.getScalar (addSpec a b) 0 = Tensor.getScalar a 0 + Tensor.getScalar b 0 := by
  first
    | simp [addSpec]
      done
    | simp only [Tensor.getScalar_eq_apply]
      simp [addSpec]
      done

/-- Synthetic value: input 2 plus the selected value 5 (weights 1 and 3,
`alpha = 1/4`) gives 7. -/
theorem identity_value (mode : Runtime.Autograd.Model.Layers.Mode) :
    (evalVar (identityValueBuilder mode) ({ id := 8 } : GraphM.Var [1])
        (testInputs 1 3) testEnv).map (fun t => Tensor.getScalar t 0) = .ok 7 := by
  rw [identity_built_value mode 1 3]
  simp only [Except.map]
  rw [getScalar_addSpec, shake_scalar]
  norm_num

/-! ### Changed skip and invalid skip reference -/

/-- Graph inputs with a projection skip's weight and bias at ids 5 and 6. -/
abbrev Γres : List Shape := [[1, 1], [1], [1, 1], [1], [1], [1, 1], [1]]

/-- A parameterized projection skip: the library's linear layer `1 → 1`. -/
def linearSkip : Runtime.Autograd.Model.Layers.Seq [1] [1] :=
  Runtime.Autograd.Model.Layers.Seq.fromLayer
    (Runtime.Autograd.Model.Layers.linear 1 1 (weightSeed := 2))

/-- The residual block with the projection skip on `skipSlice`, input id 4. -/
def linearSkipBuilder (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1])
    (skipSlice first second :
      Runtime.Autograd.Torch.RefList GraphM.Var [[1, 1], [1]]) :
    GraphM.MWith α Δ Γres (GraphM.Var [1]) :=
  residual (Γ := Γres) linearSkip firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append skipSlice
      (Runtime.Autograd.Torch.RefList.append first second)) { id := 4 }

/-- Run summary: skip id 7, branches 8 and 9, selected 10, addition 11. -/
theorem linear_skip_summary (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    summary (linearSkipBuilder α Δ mode choose (slice 5 6) (slice 0 1) (slice 2 3)) =
      .ok (11, [[1], [1], [1], [1], [1]], 0) := by
  cases mode <;> rfl

/-- Synthetic inputs: the branch fixture values, then skip weight `ws` and a
zero skip bias. -/
def residualInputs (w₁ w₂ ws : ℝ) : TensorPack ℝ Γres :=
  .cons (Tensor.full [1, 1] w₁) (.cons (Tensor.full [1] 0)
    (.cons (Tensor.full [1, 1] w₂) (.cons (Tensor.full [1] 0)
      (.cons (Tensor.full [1] 2)
        (.cons (Tensor.full [1, 1] ws) (.cons (Tensor.full [1] 0) .nil))))))

/-- The projection-skip residual over reals. -/
abbrev linearSkipValueBuilder (mode : Runtime.Autograd.Model.Layers.Mode) :
    GraphM.MWith ℝ (ModernShakeGraph.Environment ℝ [1]) Γres (GraphM.Var [1]) :=
  linearSkipBuilder ℝ (ModernShakeGraph.Environment ℝ [1]) mode id
    (slice 5 6) (slice 0 1) (slice 2 3)

/-- The value at id 11 of the actual built graph is the skip's linear value
plus the selected value. -/
theorem linear_skip_built_value (mode : Runtime.Autograd.Model.Layers.Mode)
    (w₁ w₂ ws : ℝ) :
    evalVar (linearSkipValueBuilder mode) ({ id := 11 } : GraphM.Var [1])
        (residualInputs w₁ w₂ ws) testEnv =
      .ok (addSpec (linearOut ws)
        (ModernShakeOperation.forward testEnv.alpha (linearOut w₁) (linearOut w₂))) := by
  cases mode <;> rfl

/-- Changed skip: with the same branch values and input, a projection skip of
weight 2 gives `2 * 2 + 5 = 9`. The identity skip gives 7
(`identity_value`). -/
theorem linear_skip_value (mode : Runtime.Autograd.Model.Layers.Mode) :
    (evalVar (linearSkipValueBuilder mode) ({ id := 11 } : GraphM.Var [1])
        (residualInputs 1 3 2) testEnv).map (fun t => Tensor.getScalar t 0) = .ok 9 := by
  rw [linear_skip_built_value mode 1 3 2]
  simp only [Except.map]
  rw [getScalar_addSpec, linearOut_value, shake_scalar]
  norm_num

/-- Invalid skip reference: weight id 9 lies outside the seven graph inputs.
The skip's actual `GraphM.linear` check fails first. -/
theorem invalid_skip_run (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode) :
    StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γres) linearSkip mode
        (slice 9 6) { id := 4 }) GraphM.empty =
      .error "typed GraphM: invalid id=9 for ctxLen=7" := by
  cases mode <;> rfl

/-- The residual composition returns that skip error unchanged; no branch or
addition runs. -/
theorem invalid_skip (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    StateT.run (linearSkipBuilder α Δ mode choose (slice 9 6) (slice 0 1) (slice 2 3))
        GraphM.empty =
      .error "typed GraphM: invalid id=9 for ctxLen=7" :=
  residual_skip_error linearSkip firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append (slice 9 6)
      (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3)))
    { id := 4 } GraphM.empty _ (invalid_skip_run α Δ mode)

/-! ### Observer regression (diagnostic fixture)

The theorems below count observer closures in the builder state. Nothing here
executes an observer or mutates a persistent buffer, and no count proves that
either happens. -/

/-- Diagnostic fixture only. It is neither a designated layer nor a new operation
contract. It is a one-buffer layer:

- its forward returns its input;
- its explicit update callback returns the buffer unchanged;
- it declares `updateBuffers` and leaves `updatesBuffersInForward` false.

So `Seq.forwardState` calls the graph `Ops` observer hook in `.train` mode
only. -/
def observedIdentity : Runtime.Autograd.Model.Layers.Layer [1] [1] :=
  { kind := "ObservedIdentity"
    stateShapes := [[1]]
    initState := .cons (Tensor.zeros (α := Float) [1]) .nil
    requiresGrad := #[false]
    updateBuffers := some (fun _ {α} _ _ state _ => pure state)
    forward := fun _ {α} _ _ => fun {m} _ _ => fun _ x => pure (f := m) x }

/-- The fixture as a one-layer sequence, used as the residual skip. -/
def observedSkip : Runtime.Autograd.Model.Layers.Seq [1] [1] :=
  Runtime.Autograd.Model.Layers.Seq.fromLayer observedIdentity

/-- Graph inputs: the branch fixture's five, then the skip buffer at id 5. -/
abbrev Γobs : List Shape := [[1, 1], [1], [1, 1], [1], [1], [1]]

/-- The skip's state slice: buffer reference 5. -/
def bufferSlice : Runtime.Autograd.Torch.RefList GraphM.Var [[1]] :=
  .cons ({ id := 5 } : GraphM.Var [1]) .nil

/-- The residual block with the observed skip and the two existing linear
branches. -/
def observedBuilder (α Δ : Type) [Storage α] [Context α]
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    GraphM.MWith α Δ Γobs (GraphM.Var [1]) :=
  residual (Γ := Γobs) observedSkip firstBranch secondBranch mode choose
    (Runtime.Autograd.Torch.RefList.append bufferSlice
      (Runtime.Autograd.Torch.RefList.append (slice 0 1) (slice 2 3))) { id := 4 }

/-- The skip's actual `Seq.forwardState` returns the input id 4 and appends no
node. In `.train` mode it calls the graph `Ops` observer hook once; in `.eval`
mode it does not. -/
theorem observed_skip_runs (α Δ : Type) [Storage α] [Context α] :
    Except.map (fun r => (r.1.id, r.2.nodeShapes, r.2.bufferUpdates.size))
        (StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γobs) observedSkip .train
          bufferSlice { id := 4 }) GraphM.empty) = .ok (4, [], 1) ∧
    Except.map (fun r => (r.1.id, r.2.nodeShapes, r.2.bufferUpdates.size))
        (StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γobs) observedSkip .eval
          bufferSlice { id := 4 }) GraphM.empty) = .ok (4, [], 0) :=
  ⟨rfl, rfl⟩

/-- The observer recorded by the skip survives the two linear branches, the
selected node and the final addition. In `.train` mode the residual's final
observer array is exactly the skip run's array, closure for closure. -/
theorem observer_survives (α Δ : Type) [Storage α] [Context α]
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    Except.map (fun r => r.2.bufferUpdates)
        (StateT.run (observedBuilder α Δ .train choose) GraphM.empty) =
      Except.map (fun r => r.2.bufferUpdates)
        (StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γobs) observedSkip .train
          bufferSlice { id := 4 }) GraphM.empty) :=
  rfl

/-- Counts for the whole residual run: one observer in `.train` mode and none
in `.eval` mode. The addition is id 9 after four intermediate nodes. -/
theorem observed_summary (α Δ : Type) [Storage α] [Context α]
    (choose : Δ → ModernShakeGraph.Environment α [1]) :
    summary (observedBuilder α Δ .train choose) =
      .ok (9, [[1], [1], [1], [1]], 1) ∧
    summary (observedBuilder α Δ .eval choose) =
      .ok (9, [[1], [1], [1], [1]], 0) :=
  ⟨rfl, rfl⟩

end

end ModernShakeResidualChecks
