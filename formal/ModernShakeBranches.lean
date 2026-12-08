import ModernShakeSelected
import NN.Runtime.Autograd.Model.Layers.Seq
import NN.Runtime.Autograd.Torch.Core.Trainer.GraphOps

/-!
Two existing sequential model branches composed with the selected Shake-Shake
node in the pinned typed-graph builder `GraphM.MWith α Δ Γ`.

The concatenated branch-state references are divided by the library's
`RefList.split`. Each branch is the unchanged `Seq.forwardState`, interpreted
by the library's `Torch.Ops` instance for `GraphM.MWith α Δ Γ`, on the same
input reference and the same explicit `Mode`. `ModernShakeSelected.append`
then records the selected node on the two actual branch outputs. Its forward
reads `alpha` and its prescribed reverse reads `beta` from the environment
supplied to each later execution; the two coefficients remain distinct.

Scope. This is one builder composition, not the paper architecture, a trainer
or a measurement. The `Ops` interface has no custom-node field, so this
composition is specific to the graph builder; it is not a backend-polymorphic
`Layer` such as `Layer.combineBranches`, whose combiner must exist for every
`Ops` backend. Entries of `bufferUpdates` are deferred observer closures
recorded during graph building; nothing here executes them or updates
persistent buffers. Coefficients are selected from the supplied environment;
no seed, generator state, draw schedule or distribution is modeled. Statements
are generic in the scalar carrier and assert nothing about native
floating-point execution or kernels. Theorems about successful branch runs take
those runs as hypotheses: they are compositional facts about this builder, not
assertions that a particular model's branches succeed.
-/

namespace ModernShakeBranches

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx)
open Runtime.Autograd.TypedGraph

/-- One existing branch: the unchanged `Seq.forwardState`, run in the typed
graph builder through the library's `Ops` instance. The result type is written
with that instance's reference type `GraphM.Var`. In `.train` mode the library
call records a buffer observer for each layer that has `updateBuffers` and does
not update buffers inside its own forward. -/
def runBranch {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (model : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (refs : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes model))
    (x : GraphM.Var σ) : GraphM.MWith α Δ Γ (GraphM.Var τ) :=
  Runtime.Autograd.Model.Layers.Seq.forwardState model
    (α := α) (m := GraphM.MWith α Δ Γ) mode refs x

/-- `runBranch` is the library call itself. -/
theorem runBranch_eq {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (model : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (refs : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes model))
    (x : GraphM.Var σ) :
    runBranch (α := α) (Δ := Δ) (Γ := Γ) model mode refs x =
      Runtime.Autograd.Model.Layers.Seq.forwardState model
        (α := α) (m := GraphM.MWith α Δ Γ) mode refs x :=
  rfl

/-- The library's split of the concatenated branch-state references: the first
branch's block, then the second branch's block. -/
def branchRefs {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g)) :
    Runtime.Autograd.Torch.RefList GraphM.Var
        (Runtime.Autograd.Model.Layers.Seq.stateShapes f) ×
      Runtime.Autograd.Torch.RefList GraphM.Var
        (Runtime.Autograd.Model.Layers.Seq.stateShapes g) :=
  Runtime.Autograd.Torch.RefList.split (Ref := GraphM.Var)
    (ss₁ := Runtime.Autograd.Model.Layers.Seq.stateShapes f)
    (ss₂ := Runtime.Autograd.Model.Layers.Seq.stateShapes g) ps

/-- Each branch receives exactly its own supplied block of references. -/
theorem branchRefs_append {σ τ : Shape}
    (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (first : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f))
    (second : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes g)) :
    branchRefs f g (Runtime.Autograd.Torch.RefList.append first second) =
      (first, second) :=
  Runtime.Autograd.Torch.RefList.split_append first second

/-- The split drops and reorders no reference. -/
theorem branchRefs_append_split {σ τ : Shape}
    (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g)) :
    Runtime.Autograd.Torch.RefList.append
        (branchRefs f g ps).1 (branchRefs f g ps).2 = ps :=
  Runtime.Autograd.Torch.RefList.append_split
    (ss₁ := Runtime.Autograd.Model.Layers.Seq.stateShapes f) ps

/-- The source composition: split the branch-state references, run the first
existing branch and then the second on the same input and explicit mode, then
append the selected Shake node to their actual outputs. -/
def branches {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) : GraphM.MWith α Δ Γ (GraphM.Var τ) := do
  let refs := branchRefs f g ps
  let firstOutput ← runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode refs.1 x
  let secondOutput ← runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode refs.2 x
  ModernShakeSelected.append (Γ := Γ) choose firstOutput secondOutput

/-- Exact decomposition of one builder run from any state: the first branch
from that state, the second branch from the first branch's final state, then
the selected append from the second branch's final state. Every error of an
earlier step is returned unchanged. -/
theorem branches_run {α Δ : Type} [Storage α] [Context α] {Γ : List Shape}
    {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state =
      Except.bind
        (StateT.run
          (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state)
        (fun p => Except.bind
          (StateT.run
            (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x) p.2)
          (fun q => StateT.run
            (ModernShakeSelected.append (Γ := Γ) choose p.1 q.1) q.2)) := by
  rfl

/-- A failed first branch returns its own error; nothing later runs. -/
theorem branches_first_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ) (message : String)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .error message) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state = .error message := by
  rw [branches_run f g mode choose ps x state, hfirst] <;> rfl

/-- After a successful first branch, the run continues from its final state
with the second branch on the same input, then the selected append. -/
theorem branches_after_first {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (firstOutput : GraphM.Var τ) (afterFirst : GraphM.StateWith α Δ Γ)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .ok (firstOutput, afterFirst)) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state =
      Except.bind
        (StateT.run
          (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
          afterFirst)
        (fun q => StateT.run
          (ModernShakeSelected.append (Γ := Γ) choose firstOutput q.1) q.2) := by
  rw [branches_run f g mode choose ps x state, hfirst] <;> rfl

/-- A failed second branch returns its own error; the node is not appended. -/
theorem branches_second_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (firstOutput : GraphM.Var τ) (afterFirst : GraphM.StateWith α Δ Γ)
    (message : String)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .ok (firstOutput, afterFirst))
    (hsecond : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
        afterFirst = .error message) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state = .error message := by
  rw [branches_after_first f g mode choose ps x state firstOutput afterFirst hfirst,
    hsecond] <;> rfl

/-- Success: both branch runs succeed and both parent checks succeed. The
returned id is the appended node. That node is the selected Shake node on the
two actual branch outputs, appended after everything the branches recorded.
The observer array is exactly the one left by the two branch executions. -/
theorem branches_success {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (firstOutput secondOutput : GraphM.Var τ)
    (afterFirst afterSecond : GraphM.StateWith α Δ Γ)
    (ix iy : Idx (Γ ++ afterSecond.nodeShapes) τ)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .ok (firstOutput, afterFirst))
    (hsecond : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
        afterFirst = .ok (secondOutput, afterSecond))
    (hx : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes firstOutput = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes secondOutput = .ok iy) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state =
      .ok ({ id := Γ.length + afterSecond.nodeShapes.length },
        { nodeShapes := afterSecond.nodeShapes ++ [τ]
          data := .snoc afterSecond.data (ModernShakeSelected.node choose ix iy)
          bufferUpdates := afterSecond.bufferUpdates }) := by
  rw [branches_after_first f g mode choose ps x state firstOutput afterFirst hfirst,
    hsecond] <;>
    exact ModernShakeSelected.append_success choose afterSecond
      firstOutput secondOutput ix iy hx hy

/-- After both branches succeed, a failed first parent check (the first branch
output) returns its error. -/
theorem branches_append_first_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (firstOutput secondOutput : GraphM.Var τ)
    (afterFirst afterSecond : GraphM.StateWith α Δ Γ) (message : String)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .ok (firstOutput, afterFirst))
    (hsecond : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
        afterFirst = .ok (secondOutput, afterSecond))
    (hx : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes firstOutput =
      .error message) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state = .error message := by
  rw [branches_after_first f g mode choose ps x state firstOutput afterFirst hfirst,
    hsecond] <;>
    exact ModernShakeSelected.append_first_error choose afterSecond
      firstOutput secondOutput message hx

/-- After both branches and the first parent check succeed, a failed second
parent check (the second branch output) returns its error. -/
theorem branches_append_second_error {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (firstOutput secondOutput : GraphM.Var τ)
    (afterFirst afterSecond : GraphM.StateWith α Δ Γ)
    (ix : Idx (Γ ++ afterSecond.nodeShapes) τ) (message : String)
    (hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
        .ok (firstOutput, afterFirst))
    (hsecond : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
        afterFirst = .ok (secondOutput, afterSecond))
    (hx : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes firstOutput = .ok ix)
    (hy : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes secondOutput =
      .error message) :
    StateT.run (branches (Γ := Γ) f g mode choose ps x) state = .error message := by
  rw [branches_after_first f g mode choose ps x state firstOutput afterFirst hfirst,
    hsecond] <;>
    exact ModernShakeSelected.append_second_error choose afterSecond
      firstOutput secondOutput ix message hx hy

/-- Converse: every successful run arises from successful runs of both branches,
in order. Exactly one node is appended after them, and the final observer array
is the one produced by the second branch's run, which started from the first
branch's final state. -/
theorem branches_ok {α Δ : Type} [Storage α] [Context α]
    {Γ : List Shape} {σ τ : Shape} (f g : Runtime.Autograd.Model.Layers.Seq σ τ)
    (mode : Runtime.Autograd.Model.Layers.Mode)
    (choose : Δ → ModernShakeGraph.Environment α τ)
    (ps : Runtime.Autograd.Torch.RefList GraphM.Var
      (Runtime.Autograd.Model.Layers.Seq.stateShapes f ++
        Runtime.Autograd.Model.Layers.Seq.stateShapes g))
    (x : GraphM.Var σ) (state : GraphM.StateWith α Δ Γ)
    (result : GraphM.Var τ × GraphM.StateWith α Δ Γ)
    (h : StateT.run (branches (Γ := Γ) f g mode choose ps x) state = .ok result) :
    ∃ p q : GraphM.Var τ × GraphM.StateWith α Δ Γ,
      StateT.run
        (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state =
          .ok p ∧
      StateT.run
        (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x) p.2 =
          .ok q ∧
      result.2.nodeShapes = q.2.nodeShapes ++ [τ] ∧
      result.2.bufferUpdates = q.2.bufferUpdates := by
  cases hfirst : StateT.run
      (runBranch (α := α) (Δ := Δ) (Γ := Γ) f mode (branchRefs f g ps).1 x) state with
  | error message =>
      rw [branches_first_error f g mode choose ps x state message hfirst] at h
      cases h
  | ok first =>
      obtain ⟨firstOutput, afterFirst⟩ := first
      cases hsecond : StateT.run
          (runBranch (α := α) (Δ := Δ) (Γ := Γ) g mode (branchRefs f g ps).2 x)
          afterFirst with
      | error message =>
          rw [branches_second_error f g mode choose ps x state firstOutput afterFirst
            message hfirst hsecond] at h
          cases h
      | ok second =>
          obtain ⟨secondOutput, afterSecond⟩ := second
          cases hx : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes firstOutput with
          | error message =>
              rw [branches_append_first_error f g mode choose ps x state firstOutput
                secondOutput afterFirst afterSecond message hfirst hsecond hx] at h
              cases h
          | ok ix =>
              cases hy : GraphM.mkIdx (Γ := Γ) afterSecond.nodeShapes secondOutput with
              | error message =>
                  rw [branches_append_second_error f g mode choose ps x state
                    firstOutput secondOutput afterFirst afterSecond ix message
                    hfirst hsecond hx hy] at h
                  cases h
              | ok iy =>
                  rw [branches_success f g mode choose ps x state firstOutput
                    secondOutput afterFirst afterSecond ix iy hfirst hsecond hx hy] at h
                  cases h
                  exact ⟨(firstOutput, afterFirst), (secondOutput, afterSecond),
                    (by first | exact hfirst | rfl),
                    (by first | exact hsecond | rfl), rfl, rfl⟩

end ModernShakeBranches
