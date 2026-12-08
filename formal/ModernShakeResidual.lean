import ModernShakeBranches
import NN.Runtime.Autograd.TypedGraph.GraphM.Elementwise

/-!
One modern Shake-Shake residual-block composition in the pinned typed-graph
builder `GraphM.MWith α Δ Γ`.

The supplied references are one concatenated block: the skip's state first,
then the two branches' state. The library's `RefList.split` divides them. The
run order is fixed, and every path reads the same input reference under one
explicit `Mode`:

1. the skip path, an unchanged `Seq.forwardState` (`runBranch`);
2. the existing two-branch selected composition
   (`ModernShakeBranches.branches`), from the skip's final state;
3. the library's `GraphM.add`, with the skip output as the first operand and
   the selected two-branch output as the second.

The literal modern association is therefore
`skip + (alpha * branch1 + (1 - alpha) * branch2)`. The historical Lua forward
instead starts from the skip and adds the two weighted branches one at a time.
No equality of these associations is asserted for any scalar carrier or native
arithmetic.

Scope. This is one residual-block composition. It is not any of the following:

- the 26-layer architecture;
- the specialized shifted or downsampling shortcut;
- a full reverse sweep;
- a seeded generator schedule;
- a persistent buffer update;
- machine equivalence;
- an empirical observation;
- a method-superiority theorem.

The selected node keeps its prescribed `beta` reverse rule. Theorems about
successful path runs take those runs as hypotheses.
-/

namespace ModernShakeResidual

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph
open ModernShakeBranches

/-- The library's split of the residual block's references: the skip's block,
then the two branches' concatenated block. -/
def residualRefs {σ τ : Shape} (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g))) :
    Runtime.Autograd.Torch.RefList GraphM.Var
        (Runtime.Autograd.Model.Layers.Seq.stateShapes skip) ×
      Runtime.Autograd.Torch.RefList GraphM.Var
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g) :=
  Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := Runtime.Autograd.Model.Layers.Seq.stateShapes skip)
    (ss₂ := Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
      Runtime.Autograd.Model.Layers.Seq.stateShapes g) ps

/-- The skip and the branch composition receive exactly their supplied blocks. -/
theorem residualRefs_append {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (skipRefs : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip))
    (branchPs : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g)) :
    residualRefs skip f g (Runtime.Autograd.Torch.RefList.append skipRefs branchPs) =
      (skipRefs, branchPs) :=
  Runtime.Autograd.Torch.RefList.split_append skipRefs branchPs

/-- The graph `Ops` instance's `add` is exactly `GraphM.add`. This identifies
the operation only. The library's own `Layer.residual` calls it as
`Torch.add output input`, transformed path first and skip second. `residual`
below passes the skip first. No agreement with `Layer.residual`'s operand order
is asserted. -/
theorem graphOps_add_eq {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {s : Shape} (a b : GraphM.Var s) :
    Runtime.Autograd.Torch.Ops.add (m := GraphM.MWith α Δ Γ) (α := α) a b =
      GraphM.add (α := α) (Δ := Δ) (Γ := Γ) a b :=
  rfl

/-- The residual composition: the skip first, then the two branches from the
skip's final state, then `GraphM.add skip shake`. -/
def residual {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) : GraphM.MWith α Δ Γ (GraphM.Var τ) := do
  let refs := residualRefs skip f g ps
  let skipOutput ← runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode refs.1 x
  let shakeOutput ← branches (Γ := Γ) f g mode choose refs.2 x
  GraphM.add (α := α) (Δ := Δ) (Γ := Γ) skipOutput shakeOutput

/-- Exact state-threaded decomposition. The run is the skip from the given
state, then the branch composition from the skip's final state, then
`GraphM.add` from the branches' final state. -/
theorem residual_run {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      Except.bind
        (StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
          (residualRefs skip f g ps).1 x) state)
        (fun p => Except.bind
          (StateT.run (branches (Γ := Γ) f g mode choose
            (residualRefs skip f g ps).2 x) p.2)
          (fun q => StateT.run
            (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) p.1 q.1) q.2)) := by
  rfl

/-- A failed skip returns its own error; nothing later runs. -/
theorem residual_skip_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ) (message : String)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .error message) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      .error message := by
  rw [residual_run skip f g mode choose ps x state, hskip] <;> rfl

/-- After a successful skip, the run continues from the skip's final state. -/
theorem residual_after_skip {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip)) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      Except.bind
        (StateT.run (branches (Γ := Γ) f g mode choose
          (residualRefs skip f g ps).2 x) afterSkip)
        (fun q => StateT.run
          (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) skipOutput q.1) q.2) := by
  rw [residual_run skip f g mode choose ps x state, hskip] <;> rfl

/-- A failed branch composition returns its own error. This covers every error
listed in `ModernShakeBranches`, including selected-node parent checks. -/
theorem residual_branches_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (message : String)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip))
    (hbranches : StateT.run (branches (Γ := Γ) f g mode choose
      (residualRefs skip f g ps).2 x) afterSkip = .error message) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      .error message := by
  rw [residual_after_skip skip f g mode choose ps x state skipOutput afterSkip hskip,
    hbranches] <;> rfl

/-- The appended addition is exactly the library's `GraphM.add` builder. It is
applied to the actual skip and selected outputs, from the state left by both
paths. Its errors and its treatment of observers are therefore those of
`GraphM.add`; see `add_first_error`, `add_second_error` and `add_success`. -/
theorem residual_after_paths {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (shakeOutput : GraphM.Var τ) (afterBranches : GraphM.StateWith α Δ Γ)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip))
    (hbranches : StateT.run (branches (Γ := Γ) f g mode choose
      (residualRefs skip f g ps).2 x) afterSkip = .ok (shakeOutput, afterBranches)) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      StateT.run (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) skipOutput shakeOutput)
        afterBranches := by
  rw [residual_after_skip skip f g mode choose ps x state skipOutput afterSkip hskip,
    hbranches] <;> rfl

/-- `GraphM.add` returns its first parent-check error. The unfolding below
follows the validated pattern of `ModernShakeGraph.append_eq_appendDo`. -/
theorem add_first_error {α Δ : Type} [Storage α] [Add α] [Zero α]
    {Γ : List Shape} {s : Shape} (state : GraphM.StateWith α Δ Γ)
    (a b : GraphM.Var s) (message : String)
    (ha : GraphM.mkIdx (Γ := Γ) state.nodeShapes a = .error message) :
    StateT.run (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) a b) state =
      .error message := by
  cases state with
  | mk ss g updates =>
      have ha' : GraphM.mkIdx (Γ := Γ) ss a = .error message := ha
      change Except.bind
          (Except.bind (GraphM.mkIdx (Γ := Γ) ss a)
            (fun j => Except.ok (j,
              ({ nodeShapes := ss, data := g, bufferUpdates := updates } :
                GraphM.StateWith α Δ Γ))))
          _ = _
      rw [ha'] <;> rfl

/-- `GraphM.add` returns its second parent-check error after the first check
succeeds. -/
theorem add_second_error {α Δ : Type} [Storage α] [Add α] [Zero α]
    {Γ : List Shape} {s : Shape} (state : GraphM.StateWith α Δ Γ)
    (a b : GraphM.Var s) (ia : Idx (Γ ++ state.nodeShapes) s) (message : String)
    (ha : GraphM.mkIdx (Γ := Γ) state.nodeShapes a = .ok ia)
    (hb : GraphM.mkIdx (Γ := Γ) state.nodeShapes b = .error message) :
    StateT.run (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) a b) state =
      .error message := by
  cases state with
  | mk ss g updates =>
      have ha' : GraphM.mkIdx (Γ := Γ) ss a = .ok ia := ha
      have hb' : GraphM.mkIdx (Γ := Γ) ss b = .error message := hb
      change Except.bind
          (Except.bind (GraphM.mkIdx (Γ := Γ) ss a)
            (fun j => Except.ok (j,
              ({ nodeShapes := ss, data := g, bufferUpdates := updates } :
                GraphM.StateWith α Δ Γ))))
          (fun p => Except.bind
            (Except.bind (GraphM.mkIdx (Γ := Γ) ss b)
              (fun k => Except.ok (k, p.2)))
            _) = _
      rw [ha', hb'] <;> rfl

/-- After both parent checks succeed, `GraphM.add` appends one node. The node
is taken from the library's own definition, not written here:

- its forward is `addSpec` of the two parents, in operand order;
- its reverse sends the seed to both parents;
- the observer array is unchanged.
-/
theorem add_success {α Δ : Type} [Storage α] [Add α] [Zero α]
    {Γ : List Shape} {s : Shape} (state : GraphM.StateWith α Δ Γ)
    (a b : GraphM.Var s) (ia ib : Idx (Γ ++ state.nodeShapes) s)
    (ha : GraphM.mkIdx (Γ := Γ) state.nodeShapes a = .ok ia)
    (hb : GraphM.mkIdx (Γ := Γ) state.nodeShapes b = .ok ib) :
    ∃ node : NodeData α Δ (Γ ++ state.nodeShapes) s,
      StateT.run (GraphM.add (α := α) (Δ := Δ) (Γ := Γ) a b) state =
        .ok ({ id := Γ.length + state.nodeShapes.length },
          { nodeShapes := state.nodeShapes ++ [s]
            data := .snoc state.data node
            bufferUpdates := state.bufferUpdates }) ∧
      (∀ (ctx : TensorPack α (Γ ++ state.nodeShapes)) (d : Δ),
        node.forward ctx d = addSpec (getIdx ctx ia) (getIdx ctx ib)) ∧
      (∀ (ctx : TensorPack α (Γ ++ state.nodeShapes)) (d : Δ) (δ : Tensor α s),
        node.vjp ctx d δ =
          TorchLean.TensorPack.add
            (Proofs.Autograd.Algebra.TensorPack.single ia δ)
            (Proofs.Autograd.Algebra.TensorPack.single ib δ)) := by
  cases state with
  | mk ss g updates =>
      have ha' : GraphM.mkIdx (Γ := Γ) ss a = .ok ia := ha
      have hb' : GraphM.mkIdx (Γ := Γ) ss b = .ok ib := hb
      apply Exists.intro
      refine ⟨?_, ?_, ?_⟩
      · change Except.bind
            (Except.bind (GraphM.mkIdx (Γ := Γ) ss a)
              (fun j => Except.ok (j,
                ({ nodeShapes := ss, data := g, bufferUpdates := updates } :
                  GraphM.StateWith α Δ Γ))))
            (fun p => Except.bind
              (Except.bind (GraphM.mkIdx (Γ := Γ) ss b)
                (fun k => Except.ok (k, p.2)))
              _) = _
        rw [ha', hb'] <;> rfl
      · intro ctx d
        rfl
      · intro ctx d δ
        rfl

/-- After both paths succeed, a failed check on the skip output is returned. -/
theorem residual_add_first_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (shakeOutput : GraphM.Var τ) (afterBranches : GraphM.StateWith α Δ Γ)
    (message : String)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip))
    (hbranches : StateT.run (branches (Γ := Γ) f g mode choose
      (residualRefs skip f g ps).2 x) afterSkip = .ok (shakeOutput, afterBranches))
    (ha : GraphM.mkIdx (Γ := Γ) afterBranches.nodeShapes skipOutput =
      .error message) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      .error message :=
  (residual_after_paths skip f g mode choose ps x state skipOutput afterSkip
    shakeOutput afterBranches hskip hbranches).trans
    (add_first_error afterBranches skipOutput shakeOutput message ha)

/-- After both paths and the skip check succeed, a failed check on the selected
output is returned. -/
theorem residual_add_second_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (shakeOutput : GraphM.Var τ) (afterBranches : GraphM.StateWith α Δ Γ)
    (ia : Idx (Γ ++ afterBranches.nodeShapes) τ) (message : String)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip))
    (hbranches : StateT.run (branches (Γ := Γ) f g mode choose
      (residualRefs skip f g ps).2 x) afterSkip = .ok (shakeOutput, afterBranches))
    (ha : GraphM.mkIdx (Γ := Γ) afterBranches.nodeShapes skipOutput = .ok ia)
    (hb : GraphM.mkIdx (Γ := Γ) afterBranches.nodeShapes shakeOutput =
      .error message) :
    StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
      .error message :=
  (residual_after_paths skip f g mode choose ps x state skipOutput afterSkip
    shakeOutput afterBranches hskip hbranches).trans
    (add_second_error afterBranches skipOutput shakeOutput ia message ha hb)

/-- Success. The final node is the library's addition, with the skip output as
its first parent and the selected output as its second. It is appended to the
data left by the branch run.

The final observer array is exactly `afterBranches.bufferUpdates`. That is the
array left by the branch run, which started from the skip's final state
`afterSkip` (see `residual_run`).

This theorem does not prove that the final array extends
`afterSkip.bufferUpdates`, or that any earlier prefix is preserved, for
arbitrary `Seq` layers. -/
theorem residual_success {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape}
    (skip f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes skip ++
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
          Runtime.Autograd.Model.Layers.Seq.stateShapes g)))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (skipOutput : GraphM.Var τ) (afterSkip : GraphM.StateWith α Δ Γ)
    (shakeOutput : GraphM.Var τ) (afterBranches : GraphM.StateWith α Δ Γ)
    (ia ib : Idx (Γ ++ afterBranches.nodeShapes) τ)
    (hskip : StateT.run (runBranch (α := α) (Δ := Δ) (Γ := Γ) skip mode
      (residualRefs skip f g ps).1 x) state = .ok (skipOutput, afterSkip))
    (hbranches : StateT.run (branches (Γ := Γ) f g mode choose
      (residualRefs skip f g ps).2 x) afterSkip = .ok (shakeOutput, afterBranches))
    (ha : GraphM.mkIdx (Γ := Γ) afterBranches.nodeShapes skipOutput = .ok ia)
    (hb : GraphM.mkIdx (Γ := Γ) afterBranches.nodeShapes shakeOutput = .ok ib) :
    ∃ node : NodeData α Δ (Γ ++ afterBranches.nodeShapes) τ,
      StateT.run (residual (Γ := Γ) skip f g mode choose ps x) state =
        .ok ({ id := Γ.length + afterBranches.nodeShapes.length },
          { nodeShapes := afterBranches.nodeShapes ++ [τ]
            data := .snoc afterBranches.data node
            bufferUpdates := afterBranches.bufferUpdates }) ∧
      (∀ (ctx : TensorPack α (Γ ++ afterBranches.nodeShapes)) (d : Δ),
        node.forward ctx d = addSpec (getIdx ctx ia) (getIdx ctx ib)) ∧
      (∀ (ctx : TensorPack α (Γ ++ afterBranches.nodeShapes)) (d : Δ)
          (δ : Tensor α τ),
        node.vjp ctx d δ =
          TorchLean.TensorPack.add
            (Proofs.Autograd.Algebra.TensorPack.single ia δ)
            (Proofs.Autograd.Algebra.TensorPack.single ib δ)) := by
  obtain ⟨node, hrun, hforward, hreverse⟩ :=
    add_success (α := α) (Δ := Δ) afterBranches skipOutput shakeOutput ia ib ha hb
  exact ⟨node,
    (residual_after_paths skip f g mode choose ps x state skipOutput afterSkip
      shakeOutput afterBranches hskip hbranches).trans hrun,
    hforward, hreverse⟩

end ModernShakeResidual
