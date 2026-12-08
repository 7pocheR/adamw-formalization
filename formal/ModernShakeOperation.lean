import NN.Runtime.Autograd.Engine.Core.Base

/-!
One two-branch Shake-Shake combination on the pinned TorchLean autograd tape.
The two supplied coefficient tensors have the branch shape. Their production,
including random draws and per-image broadcasting, is outside this operation.
The local backward rule is prescribed independently of the forward derivative.
-/

namespace ModernShakeOperation

open Spec TorchLean TorchLean.Tensor

/-- Pointwise complement. The subtraction is performed once for each entry. -/
def complement {α : Type} [Storage α] [OfNat α 1] [Sub α] {s : Shape}
    (coefficient : Tensor α s) : Tensor α s :=
  Tensor.map (fun c => 1 - c) coefficient

/-- Ordered forward program: multiply the first branch, complement and multiply
the second branch, then add. No scalar reassociation is assumed. -/
def forward {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (alpha x y : Tensor α s) : Tensor α s :=
  addSpec (mulSpec alpha x) (mulSpec (complement alpha) y)

/-- The independently specified local cotangents, in parent order. -/
def branchCotangents {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    {s : Shape} (beta upstream : Tensor α s) : Tensor α s × Tensor α s :=
  (mulSpec beta upstream, mulSpec (complement beta) upstream)

/-- Every branch coordinate uses its own supplied forward coefficient. -/
theorem forward_at {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (alpha x y : Tensor α s) (i : s.Coord) :
    (forward alpha x y) i = alpha i * x i + (1 - alpha i) * y i := by
  simp [forward, complement, addSpec, mulSpec, Tensor.map]

/-- Every branch coordinate uses its own supplied backward coefficient. -/
theorem branchCotangents_at {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α]
    {s : Shape} (beta upstream : Tensor α s) (i : s.Coord) :
    (branchCotangents beta upstream).1 i = beta i * upstream i ∧
      (branchCotangents beta upstream).2 i = (1 - beta i) * upstream i := by
  simp [branchCotangents, complement, mulSpec, Tensor.map]

/-- The sole operation constructor delegates lookup, shape checks, metadata and
upstream checking to the actual pinned `Tape.binary`. -/
def run {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta : Tensor α s) :
    Runtime.Autograd.Result (Runtime.Autograd.Tape α × Nat) :=
  Runtime.Autograd.Tape.binary t "shake-shake" xId yId
    (forward alpha) (fun _ _ upstream => branchCotangents beta upstream)

/-- The node that `Tape.binary` stores after successful parent lookups. This
description is used only to state and prove observations of the actual append. -/
def recordedNode {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x y : Tensor α s) : Runtime.Autograd.Node α :=
  { name := some "shake-shake"
    value := SomeTensor.ofTensor (forward alpha x y)
    requiresGrad :=
      (t.getNode? xId).any (·.requiresGrad) || (t.getNode? yId).any (·.requiresGrad)
    parents := #[xId, yId]
    backward := fun upstreamAny => do
      let upstream ← Runtime.Autograd.Tape.requireGrad (τ := s) upstreamAny
      let (dx, dy) := branchCotangents beta upstream
      pure #[(xId, SomeTensor.ofTensor dx), (yId, SomeTensor.ofTensor dy)] }

/-- Ordinary successful typed parent lookups suffice for construction. -/
theorem run_success {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x y : Tensor α s)
    (hx : Runtime.Autograd.Tape.requireValue (s := s) t xId = .ok x)
    (hy : Runtime.Autograd.Tape.requireValue (s := s) t yId = .ok y) :
    run t xId yId alpha beta =
      .ok (t.addNode (recordedNode t xId yId alpha beta x y)) := by
  simp [run, Runtime.Autograd.Tape.binary, hx, hy, recordedNode,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The actual returned id designates the appended node; the node's stored
closure returns the two specified cotangents for every correctly shaped seed. -/
theorem run_observed {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x y : Tensor α s)
    (hx : Runtime.Autograd.Tape.requireValue (s := s) t xId = .ok x)
    (hy : Runtime.Autograd.Tape.requireValue (s := s) t yId = .ok y) :
    let node := recordedNode t xId yId alpha beta x y
    let result := t.addNode node
    run t xId yId alpha beta = .ok result ∧
      result.2 = t.size ∧ result.1.size = t.size + 1 ∧
      result.1.getNode? result.2 = some node ∧
      node.name = some "shake-shake" ∧
      node.parents = #[xId, yId] ∧
      node.requiresGrad =
        ((t.getNode? xId).any (·.requiresGrad) ||
          (t.getNode? yId).any (·.requiresGrad)) ∧
      node.value = SomeTensor.ofTensor (forward alpha x y) ∧
      (∀ upstream : Tensor α s,
        node.backward (SomeTensor.ofTensor upstream) =
          .ok #[(xId, SomeTensor.ofTensor (branchCotangents beta upstream).1),
                (yId, SomeTensor.ofTensor (branchCotangents beta upstream).2)]) := by
  dsimp
  constructor
  · exact run_success t xId yId alpha beta x y hx hy
  constructor
  · exact Runtime.Autograd.Tape.addNode_id t _
  constructor
  · exact Runtime.Autograd.Tape.size_addNode t _
  constructor
  · simp [Runtime.Autograd.Tape.getNode?, Runtime.Autograd.Tape.addNode]
  simp [recordedNode, Runtime.Autograd.Tape.requireGrad, branchCotangents]

/-- The first failed typed lookup is returned without appending a node. -/
theorem run_first_error {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta : Tensor α s) (message : String)
    (hx : Runtime.Autograd.Tape.requireValue (s := s) t xId = .error message) :
    run t xId yId alpha beta = .error message := by
  simp [run, Runtime.Autograd.Tape.binary, hx, Bind.bind, Except.bind]

/-- If the first lookup succeeds, the second failed lookup is also returned. -/
theorem run_second_error {α : Type} [Storage α] [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x : Tensor α s) (message : String)
    (hx : Runtime.Autograd.Tape.requireValue (s := s) t xId = .ok x)
    (hy : Runtime.Autograd.Tape.requireValue (s := s) t yId = .error message) :
    run t xId yId alpha beta = .error message := by
  simp [run, Runtime.Autograd.Tape.binary, hx, hy,
    Bind.bind, Except.bind]

/-- The stored backward closure rejects an upstream tensor of any other shape. -/
theorem recordedNode_wrong_upstream {α : Type} [Storage α]
    [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x y : Tensor α s) (upstream : SomeTensor α)
    (hshape : upstream.shape ≠ s) :
    (recordedNode t xId yId alpha beta x y).backward upstream =
      .error "autograd: upstream gradient shape mismatch" := by
  simp [recordedNode, Runtime.Autograd.Tape.requireGrad, hshape]

/-- Successful construction identifies the exact node whose stored closure
rejects an upstream tensor of the wrong shape. -/
theorem run_wrong_upstream {α : Type} [Storage α]
    [OfNat α 1] [Sub α] [Mul α] [Add α]
    {s : Shape} (t : Runtime.Autograd.Tape α) (xId yId : Nat)
    (alpha beta x y : Tensor α s) (upstream : SomeTensor α)
    (hx : Runtime.Autograd.Tape.requireValue (s := s) t xId = .ok x)
    (hy : Runtime.Autograd.Tape.requireValue (s := s) t yId = .ok y)
    (hshape : upstream.shape ≠ s) :
    let node := recordedNode t xId yId alpha beta x y
    let result := t.addNode node
    run t xId yId alpha beta = .ok result ∧
      result.1.getNode? result.2 = some node ∧
      node.backward upstream =
        .error "autograd: upstream gradient shape mismatch" := by
  dsimp
  have h := run_observed t xId yId alpha beta x y hx hy
  dsimp at h
  rcases h with ⟨hr, _, _, hn, _, _, _, _, _⟩
  exact ⟨hr, hn, recordedNode_wrong_upstream t xId yId alpha beta x y
    upstream hshape⟩

end ModernShakeOperation
