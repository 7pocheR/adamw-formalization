import ModernShakeOperation
import NN.Runtime.Autograd.TypedGraph.GraphM.Core
import NN.Runtime.Autograd.TypedGraph.Core
import NN.Proofs.Autograd.Runtime.ShapeErasure

/-!
A Shake-Shake node in TorchLean's typed application graph. The auxiliary environment
is an argument of each evaluation and reverse execution. Its coefficients are not
differentiated graph inputs, and this file makes no assertion about their production.
The node's JVP follows the forward coefficient; its prescribed VJP follows the
independent backward coefficient. In general this is not an adjoint pair.
-/

namespace ModernShakeGraph

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Proofs.Autograd.Algebra
open Runtime.Autograd.TypedGraph

/-- Coefficients supplied for one execution, with the branch shape. -/
structure Environment (α : Type) [Storage α] (s : Shape) where
  alpha : Tensor α s
  beta : Tensor α s

/-- The actual typed node stores both parent indices and uses a compact contribution
that retains the left-to-right sum even if both indices name the same parent. -/
def node {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) : NodeData α (Environment α s) Γ s :=
  NodeData.ofLocalCompact (fun lookup => (lookup.read ix, lookup.read iy))
    (forward := fun pair env => ModernShakeOperation.forward env.alpha pair.1 pair.2)
    (jvp := fun _pair tangent env =>
      ModernShakeOperation.forward env.alpha tangent.1 tangent.2)
    (vjp := fun _pair env seed =>
      let branches := ModernShakeOperation.branchCotangents env.beta seed
      Contributions.add (Contributions.single ix branches.1)
        (Contributions.single iy branches.2))

/-- The node's forward map reads the two indexed graph parents. -/
theorem node_forward {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) (ctx : TensorPack α Γ) (env : Environment α s) :
    (node ix iy).forward ctx env =
      ModernShakeOperation.forward env.alpha (getIdx ctx ix) (getIdx ctx iy) := by
  rfl

/-- The forward tangent uses alpha, including when beta differs from alpha. -/
theorem node_jvp {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) (ctx tangent : TensorPack α Γ) (env : Environment α s) :
    (node ix iy).jvp ctx tangent env =
      ModernShakeOperation.forward env.alpha (getIdx tangent ix) (getIdx tangent iy) := by
  rfl

/-- The prescribed reverse result is the ordered sum of the two indexed
contributions. No derivative-correctness assertion is attached to this node. -/
theorem node_vjp {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) (ctx : TensorPack α Γ) (env : Environment α s)
    (seed : Tensor α s) :
    (node ix iy).vjp ctx env seed =
      TorchLean.TensorPack.add
        (Proofs.Autograd.Algebra.TensorPack.single ix
          (ModernShakeOperation.branchCotangents env.beta seed).1)
        (Proofs.Autograd.Algebra.TensorPack.single iy
          (ModernShakeOperation.branchCotangents env.beta seed).2) := by
  rfl

/-- In particular, two references to one parent are added in their original
order in the same dense context entry. -/
theorem node_repeated_parent {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix : Idx Γ s) (ctx : TensorPack α Γ) (env : Environment α s)
    (seed : Tensor α s) :
    (node ix ix).vjp ctx env seed =
      TorchLean.TensorPack.add
        (Proofs.Autograd.Algebra.TensorPack.single ix
          (ModernShakeOperation.branchCotangents env.beta seed).1)
        (Proofs.Autograd.Algebra.TensorPack.single ix
          (ModernShakeOperation.branchCotangents env.beta seed).2) :=
  node_vjp ix ix ctx env seed

/-- Pointwise statements expose the two different coefficients without any
global calculus or floating-point reassociation. -/
theorem node_forward_at {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) (ctx : TensorPack α Γ) (env : Environment α s)
    (i : s.Coord) :
    ((node ix iy).forward ctx env) i =
      env.alpha i * (getIdx ctx ix) i + (1 - env.alpha i) * (getIdx ctx iy) i := by
  rw [node_forward]
  exact ModernShakeOperation.forward_at env.alpha (getIdx ctx ix) (getIdx ctx iy) i

theorem node_jvp_at {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (ix iy : Idx Γ s) (ctx tangent : TensorPack α Γ) (env : Environment α s)
    (i : s.Coord) :
    ((node ix iy).jvp ctx tangent env) i =
      env.alpha i * (getIdx tangent ix) i +
        (1 - env.alpha i) * (getIdx tangent iy) i := by
  rw [node_jvp]
  exact ModernShakeOperation.forward_at env.alpha
    (getIdx tangent ix) (getIdx tangent iy) i

/-- This builder performs the library's checked index conversions before its
actual `GraphM.push`. The state records the resulting `GraphData`. -/
def append {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (x y : GraphM.Var s) : GraphM.MWith α (Environment α s) Γ (GraphM.Var s) :=
  fun state => do
    let ix ← GraphM.mkIdx (Γ := Γ) state.nodeShapes x
    let iy ← GraphM.mkIdx (Γ := Γ) state.nodeShapes y
    (GraphM.push state.data (node ix iy)).run state

/-- The direct `GraphM` program whose state threading the explicit `append`
definition exposes. It uses the library's `get`, `liftM`, and `push` operations. -/
def appendDo {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (x y : GraphM.Var s) : GraphM.MWith α (Environment α s) Γ (GraphM.Var s) := do
  let ⟨ss, g, _⟩ ← get
  let ix ← liftM (GraphM.mkIdx (Γ := Γ) ss x)
  let iy ← liftM (GraphM.mkIdx (Γ := Γ) ss y)
  GraphM.push g (node ix iy)

/-- The explicit state implementation and the original monadic builder are the
same program at every state, including both failing index-check paths. -/
theorem append_eq_appendDo {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (x y : GraphM.Var s) :
    append (α := α) (Γ := Γ) x y = appendDo (α := α) (Γ := Γ) x y := by
  funext state
  cases state with
  | mk ss g updates =>
      change Except.bind (GraphM.mkIdx (Γ := Γ) ss x)
          (fun ix => Except.bind (GraphM.mkIdx (Γ := Γ) ss y)
            (fun iy => (GraphM.push g (node ix iy)).run
              { nodeShapes := ss, data := g, bufferUpdates := updates })) =
        Except.bind
          (Except.bind (GraphM.mkIdx (Γ := Γ) ss x)
            (fun ix => Except.ok
              (ix, { nodeShapes := ss, data := g, bufferUpdates := updates })))
          (fun (ix, st') =>
            Except.bind
              (Except.bind (GraphM.mkIdx (Γ := Γ) ss y)
                (fun iy => Except.ok (iy, st')))
              (fun (iy, st'') => (GraphM.push g (node ix iy)).run st''))
      cases hx : GraphM.mkIdx (Γ := Γ) ss x with
      | error message =>
          simp only [hx, Except.bind]
      | ok ix =>
          cases hy : GraphM.mkIdx (Γ := Γ) ss y with
          | error message =>
              simp only [hx, hy, Except.bind]
          | ok iy =>
              simp only [hx, hy, Except.bind]

/-- Successful ordinary index checks determine the exact appended graph and id. -/
theorem append_success {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (state : GraphM.StateWith α (Environment α s) Γ)
    (x y : GraphM.Var s) (ix iy : Idx (Γ ++ state.nodeShapes) s)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) state.nodeShapes y = .ok iy) :
    (append x y).run state =
      .ok ({ id := Γ.length + state.nodeShapes.length },
        { nodeShapes := state.nodeShapes ++ [s]
          data := .snoc state.data (node ix iy)
          bufferUpdates := state.bufferUpdates }) := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node jx jy)).run state)) = _
  rw [hx, hy] <;> rfl

/-- A failed first index check returns its original builder error. -/
theorem append_first_error {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (state : GraphM.StateWith α (Environment α s) Γ)
    (x y : GraphM.Var s) (message : String)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .error message) :
    (append x y).run state = .error message := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node jx jy)).run state)) = _
  rw [hx] <;> rfl

/-- The second index check is reached after the first succeeds and preserves
its own error. This covers both bounds and shape failures. -/
theorem append_second_error {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {Γ : List Shape} {s : Shape}
    (state : GraphM.StateWith α (Environment α s) Γ)
    (x y : GraphM.Var s) (ix : Idx (Γ ++ state.nodeShapes) s)
    (message : String)
    (hx : GraphM.mkIdx (Γ := Γ) state.nodeShapes x = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) state.nodeShapes y = .error message) :
    (append x y).run state = .error message := by
  change Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes x)
      (fun jx => Except.bind (GraphM.mkIdx (Γ := Γ) state.nodeShapes y)
        (fun jy => (GraphM.push state.data (node jx jy)).run state)) = _
  rw [hx, hy] <;> rfl

/-- The two input positions in the concrete application graph. -/
def first {s : Shape} : Idx [s, s] s := ⟨⟨0, by simp⟩, rfl⟩
def second {s : Shape} : Idx [s, s] s := ⟨⟨1, by simp⟩, rfl⟩

def inputs {α : Type} [Storage α] {s : Shape}
    (x y : Tensor α s) : TensorPack α [s, s] := TensorPack.pair x y

/-- The concrete application graph is the data produced by the successful
`GraphM.run (append ...)` below, rather than an independent semantic contract. -/
def graph (α : Type) [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] (s : Shape) :
    GraphData α (Environment α s) [s, s] [s] :=
  .snoc .nil (node (first (s := s)) (second (s := s)))

theorem graph_output {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) :
    (GraphData.eval (graph α s) (inputs x y) env).tail.tail.head =
      ModernShakeOperation.forward env.alpha x y := by
  rfl

theorem graph_jvp_output {α : Type} [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] {s : Shape}
    (x y dx dy : Tensor α s) (env : Environment α s) :
    (GraphData.jvpCtx (graph α s) (inputs x y) (inputs dx dy) env).tail.tail.head =
      ModernShakeOperation.forward env.alpha dx dy := by
  rfl

theorem builder_graph (α : Type) [Storage α] [OfNat α 1] [Sub α]
    [Mul α] [Add α] [Zero α] (s : Shape) :
    GraphM.run (append (α := α) (Γ := [s, s])
      ({ id := 0 } : GraphM.Var s) ({ id := 1 } : GraphM.Var s)) =
      .ok ({ id := 2 },
        { nodeShapes := [s]
          data := graph α s
          bufferUpdates := #[] }) := by
  have hx : GraphM.mkIdx (Γ := [s, s]) [] ({ id := 0 } : GraphM.Var s) =
      .ok (first (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, first]
  have hy : GraphM.mkIdx (Γ := [s, s]) [] ({ id := 1 } : GraphM.Var s) =
      .ok (second (s := s)) := by
    simp [GraphM.mkIdx, GraphM.ctxLen, second]
  have h := append_success
    (state := (GraphM.empty : GraphM.StateWith α (Environment α s) [s, s]))
    ({ id := 0 } : GraphM.Var s) ({ id := 1 } : GraphM.Var s)
    (first (s := s)) (second (s := s)) hx hy
  simpa [GraphM.run, GraphM.empty, graph] using h

/-- The full tape and saved context depend on the environment supplied to this
call. The same graph can therefore be reused with new coefficient tensors. -/
def lowered {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) :
    Runtime.Autograd.Tape α × TensorPack α [s, s, s] :=
  Graph.lowerGraphDataToTape (graph α s) (inputs x y) env

theorem lowered_forward {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) :
    (lowered x y env).2 = GraphData.eval (graph α s) (inputs x y) env := by
  exact Graph.lowerGraphDataToTape_ctx_eq_eval (graph α s) (inputs x y) env

/-- The application graph's default local validation succeeds, and checked
lowering yields exactly its pure tape and saved context. -/
theorem checked_lowered {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) :
    Runtime.Autograd.TypedGraph.lowerToTapeChecked
      (graph α s) (inputs x y) env = .ok (lowered x y env) := by
  rfl

/-- Read the final node from the full typed graph context. -/
def output {s : Shape} : Idx [s, s, s] s :=
  Idx.last (Γ := [s, s]) (ss := []) (τ := s)

/-- Checked application lowering, actual dense reverse, and checked shape recovery. -/
def sweep {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) (seed : Tensor α s) :
    Except String (TensorPack α [s, s, s]) := do
  let (tape, _) ← Runtime.Autograd.TypedGraph.lowerToTapeChecked
    (graph α s) (inputs x y) env
  let erased ← Runtime.Autograd.TypedGraph.backwardDenseAllFrom
    (Γ := [s, s]) (ss := [s]) (t := tape) output seed
  TensorPack.ofShapeErasedArray (shapes := [s, s, s]) erased

/-- The runtime reverse result is the reverse of the same data created by the
builder. This identifies lowering, dense backward and shape recovery together. -/
theorem sweep_eq {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) (seed : Tensor α s) :
    sweep x y env seed = .ok
      (GraphData.backpropAllCtx (graph α s) (inputs x y) env
        (Proofs.Autograd.Algebra.TensorPack.single (output (s := s)) seed)) := by
  simp [sweep, lowered,
    checked_lowered,
    Runtime.Autograd.TypedGraph.backwardDenseAllFrom_lowerGraphDataToTape_eq_backpropAllCtx,
    Bind.bind, Except.bind, TensorPack.ofShapeErasedArray_toShapeErasedArray]

/-- Literal ordered generic result. The initial zeros and the two local zero
entries remain visible; they cannot be erased under `[Add α] [Zero α]` alone. -/
theorem sweep_ordered {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    [Add α] [Zero α] {s : Shape}
    (x y : Tensor α s) (env : Environment α s) (seed : Tensor α s) :
    sweep x y env seed =
      .ok (.cons
        (addSpec (Tensor.full s (0 : α))
          (addSpec (ModernShakeOperation.branchCotangents env.beta seed).1
            (Tensor.full s (0 : α))))
        (.cons
          (addSpec (Tensor.full s (0 : α))
            (addSpec (Tensor.full s (0 : α))
              (ModernShakeOperation.branchCotangents env.beta seed).2))
          (.cons seed .nil))) := by
  rw [sweep_eq]
  rfl

end ModernShakeGraph
