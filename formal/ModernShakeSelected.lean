import ModernShakeGraph

/-!
Each typed Shake node receives an explicit selector from the graph's execution
environment. This permits different nodes of the same shape to read different
coefficient tensors during one evaluation. The selectors do not generate random
values or impose a sampling law.
-/

namespace ModernShakeSelected

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph

/-- One node's coefficients are selected from the enclosing execution environment. -/
def node {α Δ : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (ix iy : Idx Γ s) : NodeData α Δ Γ s :=
  NodeData.ofLocalCompact (fun lookup => (lookup.read ix, lookup.read iy))
    (forward := fun pair env =>
      ModernShakeOperation.forward (choose env).alpha pair.1 pair.2)
    (jvp := fun _pair tangent env =>
      ModernShakeOperation.forward (choose env).alpha tangent.1 tangent.2)
    (vjp := fun _pair env seed =>
      let branches := ModernShakeOperation.branchCotangents (choose env).beta seed
      Contributions.add (Contributions.single ix branches.1)
        (Contributions.single iy branches.2))

theorem node_forward {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (ix iy : Idx Γ s) (ctx : TensorPack α Γ) (env : Δ) :
    (node choose ix iy).forward ctx env =
      ModernShakeOperation.forward (choose env).alpha
        (getIdx ctx ix) (getIdx ctx iy) := by
  rfl

theorem node_jvp {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (ix iy : Idx Γ s) (ctx tangent : TensorPack α Γ) (env : Δ) :
    (node choose ix iy).jvp ctx tangent env =
      ModernShakeOperation.forward (choose env).alpha
        (getIdx tangent ix) (getIdx tangent iy) := by
  rfl

/-- The ordered dense contribution keeps distinct beta and both parent positions,
including the case in which they are the same position. -/
theorem node_vjp {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (ix iy : Idx Γ s) (ctx : TensorPack α Γ) (env : Δ)
    (seed : Tensor α s) :
    (node choose ix iy).vjp ctx env seed =
      TorchLean.TensorPack.add
        (Proofs.Autograd.Algebra.TensorPack.single ix
          (ModernShakeOperation.branchCotangents (choose env).beta seed).1)
        (Proofs.Autograd.Algebra.TensorPack.single iy
          (ModernShakeOperation.branchCotangents (choose env).beta seed).2) := by
  rfl

/-- Checked index conversion and the actual GraphM push, in that order. -/
def append {α Δ : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (x y : GraphM.Var s) : GraphM.MWith α Δ Γ (GraphM.Var s) :=
  fun state => do
    let ix ← GraphM.mkIdx (Γ := Γ) state.nodeShapes x
    let iy ← GraphM.mkIdx (Γ := Γ) state.nodeShapes y
    (GraphM.push state.data (node choose ix iy)).run state

theorem append_success {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (state : GraphM.StateWith α Δ Γ) (x y : GraphM.Var s)
    (ix iy : Idx (Γ ++ state.nodeShapes) s)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) state.nodeShapes y = .ok iy) :
    (append choose x y).run state =
      .ok ({ id := Γ.length + state.nodeShapes.length },
        { nodeShapes := state.nodeShapes ++ [s]
          data := .snoc state.data (node choose ix iy)
          bufferUpdates := state.bufferUpdates }) := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node choose jx jy)).run state)) = _
  rw [hx, hy]; rfl

theorem append_first_error {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (state : GraphM.StateWith α Δ Γ) (x y : GraphM.Var s)
    (message : String)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .error message) :
    (append choose x y).run state = .error message := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node choose jx jy)).run state)) = _
  rw [hx]; rfl

theorem append_second_error {α Δ : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (choose : Δ → ModernShakeGraph.Environment α s)
    (state : GraphM.StateWith α Δ Γ) (x y : GraphM.Var s)
    (ix : Idx (Γ ++ state.nodeShapes) s) (message : String)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) state.nodeShapes y = .error message) :
    (append choose x y).run state = .error message := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node choose jx jy)).run state)) = _
  rw [hx, hy]; rfl

/-- Two coefficient pairs, independently selectable for this graph. Their
origin, distribution, and reuse between executions are external obligations. -/
structure PairEnvironment (α : Type) [Storage α] (s : Shape) where
  first : ModernShakeGraph.Environment α s
  second : ModernShakeGraph.Environment α s

def selectFirst {α : Type} [Storage α] {s : Shape} :
    PairEnvironment α s → ModernShakeGraph.Environment α s :=
  fun env => env.first

def selectSecond {α : Type} [Storage α] {s : Shape} :
    PairEnvironment α s → ModernShakeGraph.Environment α s :=
  fun env => env.second

def first {s : Shape} : Idx [s, s] s := ModernShakeGraph.first
def second {s : Shape} : Idx [s, s] s := ModernShakeGraph.second
def previous {s : Shape} : Idx [s, s, s] s := ⟨⟨2, by simp⟩, rfl⟩
def secondInput {s : Shape} : Idx [s, s, s] s := ⟨⟨1, by simp⟩, rfl⟩

/-- The second node consumes the first node's output and the original second
input. Both nodes have the same shape but read different environment fields. -/
def graph (α : Type) [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] (s : Shape) :
    GraphData α (PairEnvironment α s) [s, s] [s, s] :=
  .snoc (.snoc .nil (node selectFirst (first (s := s)) (second (s := s))))
    (node selectSecond (previous (s := s)) (secondInput (s := s)))

def builder (α : Type) [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] (s : Shape) :
    GraphM.MWith α (PairEnvironment α s) [s, s] (GraphM.Var s) := do
  let intermediate ← append selectFirst
    ({ id := 0 } : GraphM.Var s) ({ id := 1 } : GraphM.Var s)
  append selectSecond intermediate ({ id := 1 } : GraphM.Var s)

/-- Concrete builder success includes both appended nodes and the unchanged
buffer observer array. -/
theorem builder_graph (α : Type) [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] (s : Shape) :
    GraphM.run (builder α s) =
      .ok ({ id := 3 },
        { nodeShapes := [s, s]
          data := graph α s
          bufferUpdates := #[] }) := by
  have hx : GraphM.mkIdx (Γ := [s, s]) [] ({ id := 0 } : GraphM.Var s) =
      .ok (first (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, first, ModernShakeGraph.first]
  have hy : GraphM.mkIdx (Γ := [s, s]) [] ({ id := 1 } : GraphM.Var s) =
      .ok (second (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, second, ModernShakeGraph.second]
  have hfirst := append_success
    (choose := selectFirst (α := α) (s := s))
    (state := (GraphM.empty : GraphM.StateWith α (PairEnvironment α s) [s, s]))
    ({ id := 0 } : GraphM.Var s) ({ id := 1 } : GraphM.Var s)
    (first (s := s)) (second (s := s)) hx hy
  have hz : GraphM.mkIdx (Γ := [s, s]) [s] ({ id := 2 } : GraphM.Var s) =
      .ok (previous (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, previous]
  have hy' : GraphM.mkIdx (Γ := [s, s]) [s] ({ id := 1 } : GraphM.Var s) =
      .ok (secondInput (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, secondInput]
  have hsecond := append_success
    (choose := selectSecond (α := α) (s := s))
    (state := ({
      nodeShapes := [s]
      data := GraphData.snoc GraphData.nil
        (node selectFirst (first (s := s)) (second (s := s)))
      bufferUpdates := #[] } : GraphM.StateWith α (PairEnvironment α s) [s, s]))
    ({ id := 2 } : GraphM.Var s) ({ id := 1 } : GraphM.Var s)
    (previous (s := s)) (secondInput (s := s)) hz hy'
  change Except.bind
      ((append (α := α) (Γ := [s, s])
        (selectFirst (α := α) (s := s))
        ({ id := 0 } : GraphM.Var s)
        ({ id := 1 } : GraphM.Var s)).run
        (GraphM.empty : GraphM.StateWith α (PairEnvironment α s) [s, s]))
      (fun (intermediate, state) =>
        (append (α := α) (Γ := [s, s])
          (selectSecond (α := α) (s := s)) intermediate
          ({ id := 1 } : GraphM.Var s)).run state) = _
  rw [hfirst]
  simpa [graph, GraphM.empty, Except.bind] using hsecond

theorem graph_output {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) :
    (GraphData.eval (graph α s) (ModernShakeGraph.inputs x y) env).tail.tail.tail.head =
      ModernShakeOperation.forward env.second.alpha
        (ModernShakeOperation.forward env.first.alpha x y) y := by
  rfl

theorem graph_jvp_output {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y dx dy : Tensor α s) (env : PairEnvironment α s) :
    (GraphData.jvpCtx (graph α s) (ModernShakeGraph.inputs x y)
      (ModernShakeGraph.inputs dx dy) env).tail.tail.tail.head =
      ModernShakeOperation.forward env.second.alpha
        (ModernShakeOperation.forward env.first.alpha dx dy) dy := by
  rfl

def output {s : Shape} : Idx [s, s, s, s] s :=
  Idx.last (Γ := [s, s]) (ss := [s]) (τ := s)

def lowered {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) :
    Runtime.Autograd.Tape α × TensorPack α [s, s, s, s] :=
  Graph.lowerGraphDataToTape (graph α s) (ModernShakeGraph.inputs x y) env

theorem lowered_forward {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) :
    (lowered x y env).2 =
      GraphData.eval (graph α s) (ModernShakeGraph.inputs x y) env := by
  exact Graph.lowerGraphDataToTape_ctx_eq_eval
    (graph α s) (ModernShakeGraph.inputs x y) env

theorem checked_lowered {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) :
    Runtime.Autograd.TypedGraph.lowerToTapeChecked
      (graph α s) (ModernShakeGraph.inputs x y) env = .ok (lowered x y env) := by
  rfl

/-- Checked lowering, dense reverse, and shape recovery for the selected graph. -/
def sweep {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) (seed : Tensor α s) :
    Except String (TensorPack α [s, s, s, s]) := do
  let (tape, _) ← Runtime.Autograd.TypedGraph.lowerToTapeChecked
    (graph α s) (ModernShakeGraph.inputs x y) env
  let erased ← Runtime.Autograd.TypedGraph.backwardDenseAllFrom
    (Γ := [s, s]) (ss := [s, s]) (t := tape) output seed
  TensorPack.ofShapeErasedArray (shapes := [s, s, s, s]) erased

theorem sweep_eq {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) (seed : Tensor α s) :
    sweep x y env seed = .ok
      (GraphData.backpropAllCtx (graph α s) (ModernShakeGraph.inputs x y) env
        (Proofs.Autograd.Algebra.TensorPack.single (output (s := s)) seed)) := by
  simp [sweep, lowered, checked_lowered,
    Runtime.Autograd.TypedGraph.backwardDenseAllFrom_lowerGraphDataToTape_eq_backpropAllCtx,
    Bind.bind, Except.bind, TensorPack.ofShapeErasedArray_toShapeErasedArray]

/-- The exact generic reverse result, preserving every zero addition and the
order of both local contribution sums. -/
theorem sweep_ordered {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : PairEnvironment α s) (seed : Tensor α s) :
    let zero := Tensor.full s (0 : α)
    let later := ModernShakeOperation.branchCotangents env.second.beta seed
    let firstSeed := addSpec zero (addSpec later.1 zero)
    let earlier := ModernShakeOperation.branchCotangents env.first.beta firstSeed
    sweep x y env seed = .ok
      (.cons (addSpec (addSpec zero (addSpec zero zero))
                    (addSpec earlier.1 zero))
        (.cons (addSpec (addSpec zero (addSpec zero later.2))
                        (addSpec zero earlier.2))
          (.cons firstSeed (.cons seed .nil)))) := by
  rw [sweep_eq]
  rfl

end ModernShakeSelected
