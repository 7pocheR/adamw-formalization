import ModernShakeClassifier
import ModernBinaryTop1
import ModernGraphBatchScores
import NN.Runtime.Autograd.TypedGraph.Compiled

/-!
Evaluation of the designated Shake-Shake classifier on one supplied batch,
producing one score row per example for the existing Top1 interface.

**Program.** `ModernShakeClassifier.build` is run at FloatLib's software
binary32 (`ModernBinaryTop1.Binary32`), at a positive batch size `B`, with
the supplied `ClassifierConfig`, in `.eval` mode, with the unit environment.
No other graph, output index, prediction table or code-equivalence premise
enters the definition.

**Coefficients.** All twelve block selectors are `evaluationSelection`: every
field ignores the unit environment and returns `evaluationEnvironment`, whose
forward coefficient is the binary32 one-half word `0x3F000000` at every
coordinate. The node type also requires a reverse coefficient; it is set to
the same tensor, but this evaluation runs no reverse program, so no reverse
coefficient is read. No randomness, draw schedule or sampling law is modeled.

**Inputs.** The supplied state pack has exactly the shapes
`classifierShapes B hB cfg`. It occupies positions `0, …, n - 1` and the image
batch occupies position `n`, the reference order used by `build`
(`refsFrom … 0`, then the image id `n`). The state is a supplied checkpoint
value: it is not certified output of a training execution and does not
replace initialization; its provenance remains a separate obligation. The
supplied state tensors are used as given, without native `Float`
initializers or rational conversion. This applies to those tensors only;
configuration constants are converted by the library (see **Configuration**).

**Configuration.** The configuration is not validated. `Layer.forwardRef`
does not run a layer's `validateConfig`, and `Seq.validate` is not called, so
a configuration that the library's validating entry points reject, for
example a BatchNorm epsilon of zero, is still built and evaluated; its rows
are then finite or `nonfinite` according to the supplied state. Configuration
constants enter through the library's `Context` casts: in `.eval` each
BatchNorm reads its `Rat` epsilon as `Context.ofRat eps`, rounded once to
binary32, and does not read its configured `Float` momentum.

**Execution.** The output reference returned by that builder run is
converted by `GraphM.mkIdx` against the same state's `nodeShapes`. The
definition then makes a single `compileChecked` call on the built `data`, the
input pack and the unit environment; that is a fact about its source text.
The theorems below are equations about returned values; they state no
execution count or cost. The selected `[B, 10]` tensor is read from
`compiled.context.toPack`, all `B` rows are taken by `Tensor.unstack`, and
each row is decoded by `ModernBinaryTop1.tensorRow`. Builder, observer,
output-index and compilation failures are returned with their stage and
original message. A row containing a NaN or an infinity becomes the existing
`nonfinite` row status; it is neither dropped nor replaced.

**Observers.** A builder state may carry runtime buffer observers. In `.eval`
mode the library's `Seq.forwardState` consults the observer hook only when
the mode is `.train`; layers that update buffers in their own forward program
delegate to nested programs. This module does not prove that the complete
classifier builder leaves the observer array empty. Instead a nonempty array
is rejected, so every successful evaluation has an empty array. Nothing here
executes, discards or certifies an observer or a buffer update.

**Results.** On success, the existing batch adapter
`ModernGraphBatchScores.rows`, applied to the built graph, the converted
output index and the same inputs, succeeds with the leading-axis slices of
that graph's evaluated output, and every returned row is the decoded slice
with the same index (`evaluateBatch_success`). For a finite row, the pinned
argmax on the binary slice and the existing Top1 decision on the returned row
select the same class; a slice with a NaN or an infinity gives the
`nonfinite` status (`evaluateBatch_top1`).

**Not established.** Dataset enumeration and batch assembly, coverage of a
partial final batch, association of row `i` with an example and its label,
input preprocessing, distinct training executions, production or provenance
of the state, conversion of initial values, validity of the configuration,
success of the builder and emptiness of the observer array for every
configuration (`ModernClassifierBuildSuccess` checks one batch-one fixture
configuration only, by construction and without tensor evaluation), execution
counts or cost, agreement with native or GPU execution, and any historical
observation. The rows are
`ModernTop1.ScoreRow` values, the row type consumed by the existing
`ModernMeasurementCollection` collector; assembling them into a designated
execution's complete rows is a separate application step.
-/

namespace ModernClassifierEvaluation

open Spec TorchLean TorchLean.Tensor
open Proofs (Idx getIdx)
open Runtime.Autograd.TypedGraph

/-- IEEE binary32 in FloatLib's configured software representation. -/
abbrev Binary32 : Type := ModernBinaryTop1.Binary32

/-! ### Fixed evaluation coefficients -/

/-- Binary32 one-half: the interchange word `0x3F000000` (sign zero, biased
exponent 126, fraction zero). -/
def binary32Half : Binary32 :=
  FloatLib.Floats.ExecFloat.Binary.ofNatBits 0x3F000000

/-- Evaluation coefficients of one Shake node of shape `s`: the forward
coefficient is one-half at every coordinate. The reverse coefficient is the
same tensor; a forward evaluation does not read it. -/
def evaluationEnvironment (s : Shape) : ModernShakeGraph.Environment Binary32 s where
  alpha := TorchLean.Tensor.full s binary32Half
  beta := TorchLean.Tensor.full s binary32Half

/-- The twelve evaluation selectors. Each field ignores the unit environment
and returns the evaluation coefficients at that block's output shape. -/
def evaluationSelection (B : Nat) : ModernShakeClassifier.BlockSelection Binary32 Unit B where
  block0 := fun _ => evaluationEnvironment _
  block1 := fun _ => evaluationEnvironment _
  block2 := fun _ => evaluationEnvironment _
  block3 := fun _ => evaluationEnvironment _
  block4 := fun _ => evaluationEnvironment _
  block5 := fun _ => evaluationEnvironment _
  block6 := fun _ => evaluationEnvironment _
  block7 := fun _ => evaluationEnvironment _
  block8 := fun _ => evaluationEnvironment _
  block9 := fun _ => evaluationEnvironment _
  block10 := fun _ => evaluationEnvironment _
  block11 := fun _ => evaluationEnvironment _

/-! ### The designated builder run and its inputs -/

/-- The actual classifier builder at software binary32, unit environment,
`.eval` mode and the evaluation selectors. -/
def designatedBuild (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    Runtime.Autograd.Result
      (GraphM.Var [B, 10] ×
        GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg)) :=
  ModernShakeClassifier.build (α := Binary32) (Δ := Unit) B hB cfg
    Runtime.Autograd.Model.Layers.Mode.eval (evaluationSelection B)

/-- The library's pack concatenation: every state tensor in order, then one
image tensor. -/
def stateThenImage {ss : List Shape} {s : Shape} (state : TorchLean.TensorPack Binary32 ss)
    (image : TorchLean.Tensor Binary32 s) : TorchLean.TensorPack Binary32 (ss ++ [s]) :=
  TorchLean.TensorPack.append (ss₁ := ss) (ss₂ := [s]) state
    (TorchLean.TensorPack.singleton image)

/-- Graph inputs in the builder's reference order: the supplied state, then
the image batch. -/
def evaluationInputs (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32)) :
    TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierInputs B hB cfg) :=
  stateThenImage state images

/-- The input pack splits into exactly the supplied state and the image batch. -/
theorem evaluationInputs_split (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32)) :
    TorchLean.TensorPack.split (ss₁ := ModernShakeClassifier.classifierShapes B hB cfg)
        (ss₂ := [ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32])
        (evaluationInputs B hB cfg state images) =
      (state, TorchLean.TensorPack.singleton images) :=
  TorchLean.TensorPack.split_append state (TorchLean.TensorPack.singleton images)

/-! ### Reading and decoding the selected output -/

/-- A failure of the evaluation, by stage, with the original message. -/
inductive EvaluationFailure where
  /-- The classifier builder failed. -/
  | builder (message : String)
  /-- The built state carries this many runtime buffer observers. -/
  | observers (count : Nat)
  /-- `GraphM.mkIdx` rejected the builder's output reference. -/
  | outputIndex (message : String)
  /-- Checked compilation of the built graph failed. -/
  | execution (message : String)
  deriving DecidableEq, Repr

/-- Decoded row `row` of the selected output of one compiled execution. -/
def decodedRow {B : Nat} {Γ ss : List Shape} (index : Idx (Γ ++ ss) [B, 10])
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ ss) (row : Fin B) :
    ModernTop1.ScoreRow :=
  ModernBinaryTop1.tensorRow
    (TorchLean.Tensor.unstack (n := B) (shape := [10])
      (getIdx compiled.context.toPack index) row)

/-- Row `row` of the designated output in the pure evaluation of a graph. -/
def evaluatedRow {B : Nat} {Γ ss : List Shape}
    (data : Proofs.Autograd.Algebra.GraphData Binary32 Unit Γ ss)
    (index : Idx (Γ ++ ss) [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (row : Fin B) : TorchLean.Tensor Binary32 [10] :=
  TorchLean.Tensor.unstack (n := B) (shape := [10])
    (getIdx (Proofs.Autograd.Algebra.GraphData.eval data inputs ()) index) row

/-- Everything after a successful builder run: reject runtime observers,
convert the builder's output reference, call `compileChecked` on the built
graph, and decode every row of the selected output from the context that
call returns. The definition contains one such call; that is a fact about
its source text, not a proved execution count. -/
def evaluateBuilt {B : Nat} {Γ : List Shape} (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ) :
    Except EvaluationFailure (Fin B → ModernTop1.ScoreRow) :=
  if graph.bufferUpdates.size = 0 then
    (match GraphM.mkIdx (Γ := Γ) graph.nodeShapes output with
      | .error message => .error (.outputIndex message)
      | .ok index =>
          match Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () with
          | .error message => .error (.execution message)
          | .ok compiled => .ok (decodedRow index compiled))
  else
    .error (.observers graph.bufferUpdates.size)

/-- The designated evaluation of one batch: the actual builder run, then
`evaluateBuilt` on the state, output reference and inputs it determines. -/
def evaluateBatch (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32)) :
    Except EvaluationFailure (Fin B → ModernTop1.ScoreRow) :=
  match designatedBuild B hB cfg with
  | .error message => .error (.builder message)
  | .ok (output, graph) => evaluateBuilt graph output (evaluationInputs B hB cfg state images)

/-! ### Library compilation facts reused -/

section Library

variable {B : Nat} {Γ : List Shape}

/-- Successful compilation gives the checked tape lowering's success with the
compiled tape and context (`compileChecked_eq_lowerToTapeChecked`). -/
theorem lowerToTapeChecked_of_compileChecked {ss : List Shape}
    (data : Proofs.Autograd.Algebra.GraphData Binary32 Unit Γ ss)
    (inputs : TorchLean.TensorPack Binary32 Γ)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ ss)
    (checked : Runtime.Autograd.TypedGraph.compileChecked data inputs () = .ok compiled) :
    Runtime.Autograd.TypedGraph.lowerToTapeChecked data inputs () =
      .ok (compiled.toTape, compiled.context.toPack) := by
  have same := Runtime.Autograd.TypedGraph.compileChecked_eq_lowerToTapeChecked data inputs ()
  rw [checked] at same
  exact same.symm

/-- A compilation failure is the checked tape lowering's failure, with the
same message (`compileChecked_eq_lowerToTapeChecked`). -/
theorem lowerToTapeChecked_error_of_compileChecked {ss : List Shape}
    (data : Proofs.Autograd.Algebra.GraphData Binary32 Unit Γ ss)
    (inputs : TorchLean.TensorPack Binary32 Γ) (message : String)
    (failed : Runtime.Autograd.TypedGraph.compileChecked data inputs () = .error message) :
    Runtime.Autograd.TypedGraph.lowerToTapeChecked data inputs () = .error message := by
  have same := Runtime.Autograd.TypedGraph.compileChecked_eq_lowerToTapeChecked data inputs ()
  rw [failed] at same
  exact same.symm

/-- After successful compilation, the existing batch adapter returns the
leading-axis slices of the designated output of the pure evaluation. -/
theorem batchRows_of_compileChecked {ss : List Shape}
    (data : Proofs.Autograd.Algebra.GraphData Binary32 Unit Γ ss)
    (index : Idx (Γ ++ ss) [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ ss)
    (checked : Runtime.Autograd.TypedGraph.compileChecked data inputs () = .ok compiled) :
    ModernGraphBatchScores.rows (B := B) (classes := 10) data index inputs () =
      .ok (TorchLean.Tensor.unstack
        (getIdx (Proofs.Autograd.Algebra.GraphData.eval data inputs ()) index)) := by
  refine (ModernGraphBatchScores.rows_ok_iff (B := B) (classes := 10) data index inputs ()
    _).mpr ⟨(compiled.toTape, compiled.context.toPack),
      lowerToTapeChecked_of_compileChecked data inputs compiled checked, ?_⟩
  show TorchLean.Tensor.unstack (getIdx compiled.context.toPack index) = _
  rw [Runtime.Autograd.TypedGraph.compileChecked_context data inputs () compiled checked]

/-- A row decoded from the compiled context is the decoded row of the pure
evaluation of the same graph (`compileChecked_context`). -/
theorem decodedRow_eq_evaluatedRow {ss : List Shape}
    (data : Proofs.Autograd.Algebra.GraphData Binary32 Unit Γ ss)
    (index : Idx (Γ ++ ss) [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ ss)
    (checked : Runtime.Autograd.TypedGraph.compileChecked data inputs () = .ok compiled)
    (row : Fin B) :
    decodedRow index compiled row =
      ModernBinaryTop1.tensorRow (evaluatedRow data index inputs row) := by
  unfold decodedRow evaluatedRow
  rw [Runtime.Autograd.TypedGraph.compileChecked_context data inputs () compiled checked]

end Library

/-! ### Stages after the builder run -/

section Built

variable {B : Nat} {Γ : List Shape}

/-- A nonempty observer array is rejected with its size, before any index
conversion or execution. -/
theorem evaluateBuilt_observers (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (nonempty : graph.bufferUpdates.size ≠ 0) :
    evaluateBuilt graph output inputs = .error (.observers graph.bufferUpdates.size) := by
  first
    | (unfold evaluateBuilt; rw [if_neg nonempty]; try rfl; done)
    | (simp only [evaluateBuilt, if_neg nonempty]; done)

/-- A rejected output reference returns the original `mkIdx` message. -/
theorem evaluateBuilt_index_error (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (message : String) (empty : graph.bufferUpdates.size = 0)
    (failed : GraphM.mkIdx (Γ := Γ) graph.nodeShapes output = .error message) :
    evaluateBuilt graph output inputs = .error (.outputIndex message) := by
  first
    | (unfold evaluateBuilt; rw [if_pos empty, failed]; try rfl; done)
    | (simp only [evaluateBuilt, if_pos empty, failed]; done)

/-- A failed compilation returns its original message. -/
theorem evaluateBuilt_execution_error (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (index : Idx (Γ ++ graph.nodeShapes) [B, 10]) (message : String)
    (empty : graph.bufferUpdates.size = 0)
    (indexed : GraphM.mkIdx (Γ := Γ) graph.nodeShapes output = .ok index)
    (failed : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () =
      .error message) :
    evaluateBuilt graph output inputs = .error (.execution message) := by
  first
    | (unfold evaluateBuilt; rw [if_pos empty, indexed, failed]; try rfl; done)
    | (simp only [evaluateBuilt, if_pos empty, indexed, failed]; done)

/-- Success: every row is decoded from the context returned by
`compileChecked`. -/
theorem evaluateBuilt_success (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (index : Idx (Γ ++ graph.nodeShapes) [B, 10])
    (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ graph.nodeShapes)
    (empty : graph.bufferUpdates.size = 0)
    (indexed : GraphM.mkIdx (Γ := Γ) graph.nodeShapes output = .ok index)
    (checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () =
      .ok compiled) :
    evaluateBuilt graph output inputs = .ok (decodedRow index compiled) := by
  first
    | (unfold evaluateBuilt; rw [if_pos empty, indexed, checked]; try rfl; done)
    | (simp only [evaluateBuilt, if_pos empty, indexed, checked]; done)

/-- Converse: a successful result arises only from an empty observer array, a
successful conversion of the output reference and a successful
`compileChecked` result, and its rows are decoded from the context of that
result. -/
theorem evaluateBuilt_ok (graph : GraphM.StateWith Binary32 Unit Γ)
    (output : GraphM.Var [B, 10]) (inputs : TorchLean.TensorPack Binary32 Γ)
    (rows : Fin B → ModernTop1.ScoreRow)
    (success : evaluateBuilt graph output inputs = .ok rows) :
    graph.bufferUpdates.size = 0 ∧
      ∃ (index : Idx (Γ ++ graph.nodeShapes) [B, 10])
        (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32 Γ graph.nodeShapes),
        GraphM.mkIdx (Γ := Γ) graph.nodeShapes output = .ok index ∧
        Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () = .ok compiled ∧
        rows = decodedRow index compiled := by
  by_cases empty : graph.bufferUpdates.size = 0
  · refine ⟨empty, ?_⟩
    cases indexed : GraphM.mkIdx (Γ := Γ) graph.nodeShapes output with
    | error message =>
        rw [evaluateBuilt_index_error graph output inputs message empty indexed] at success
        cases success
    | ok index =>
        cases checked : Runtime.Autograd.TypedGraph.compileChecked graph.data inputs () with
        | error message =>
            rw [evaluateBuilt_execution_error graph output inputs index message empty indexed
              checked] at success
            cases success
        | ok compiled =>
            rw [evaluateBuilt_success graph output inputs index compiled empty indexed
              checked] at success
            cases success
            exact ⟨index, compiled, rfl, rfl, rfl⟩
  · rw [evaluateBuilt_observers graph output inputs empty] at success
    cases success

end Built

/-! ### The designated batch evaluation -/

/-- A failed builder run returns its original message. -/
theorem evaluateBatch_builder_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (message : String) (failed : designatedBuild B hB cfg = .error message) :
    evaluateBatch B hB cfg state images = .error (.builder message) := by
  first
    | (unfold evaluateBatch; rw [failed]; try rfl; done)
    | (simp only [evaluateBatch, failed]; done)

/-- After a successful builder run, evaluation continues with exactly the
returned output reference and graph state. -/
theorem evaluateBatch_of_build (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (output : GraphM.Var [B, 10])
    (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
    (built : designatedBuild B hB cfg = .ok (output, graph)) :
    evaluateBatch B hB cfg state images =
      evaluateBuilt graph output (evaluationInputs B hB cfg state images) := by
  first
    | (unfold evaluateBatch; rw [built]; try rfl; done)
    | (simp only [evaluateBatch, built]; done)

/-- Runtime buffer observers recorded by the builder are rejected, not
discarded. -/
theorem evaluateBatch_observers_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (output : GraphM.Var [B, 10])
    (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
    (built : designatedBuild B hB cfg = .ok (output, graph))
    (nonempty : graph.bufferUpdates.size ≠ 0) :
    evaluateBatch B hB cfg state images = .error (.observers graph.bufferUpdates.size) := by
  rw [evaluateBatch_of_build B hB cfg state images output graph built]
  exact evaluateBuilt_observers graph output _ nonempty

/-- A rejected builder output reference returns the original message. -/
theorem evaluateBatch_index_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (output : GraphM.Var [B, 10])
    (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
    (message : String)
    (built : designatedBuild B hB cfg = .ok (output, graph))
    (empty : graph.bufferUpdates.size = 0)
    (failed : GraphM.mkIdx (Γ := ModernShakeClassifier.classifierInputs B hB cfg)
      graph.nodeShapes output = .error message) :
    evaluateBatch B hB cfg state images = .error (.outputIndex message) := by
  rw [evaluateBatch_of_build B hB cfg state images output graph built]
  exact evaluateBuilt_index_error graph output _ message empty failed

/-- A failed compilation of the built graph returns its original message,
which is also the checked tape lowering's message and the existing batch
adapter's error. -/
theorem evaluateBatch_execution_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (output : GraphM.Var [B, 10])
    (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
    (index : Idx (ModernShakeClassifier.classifierInputs B hB cfg ++ graph.nodeShapes) [B, 10])
    (message : String)
    (built : designatedBuild B hB cfg = .ok (output, graph))
    (empty : graph.bufferUpdates.size = 0)
    (indexed : GraphM.mkIdx (Γ := ModernShakeClassifier.classifierInputs B hB cfg)
      graph.nodeShapes output = .ok index)
    (failed : Runtime.Autograd.TypedGraph.compileChecked graph.data
      (evaluationInputs B hB cfg state images) () = .error message) :
    evaluateBatch B hB cfg state images = .error (.execution message) ∧
      Runtime.Autograd.TypedGraph.lowerToTapeChecked graph.data
        (evaluationInputs B hB cfg state images) () = .error message ∧
      ModernGraphBatchScores.rows (B := B) (classes := 10) graph.data index
        (evaluationInputs B hB cfg state images) () = .error message := by
  have lowered := lowerToTapeChecked_error_of_compileChecked graph.data
    (evaluationInputs B hB cfg state images) message failed
  refine ⟨?_, lowered,
    ModernGraphBatchScores.rows_error graph.data index _ () message lowered⟩
  rw [evaluateBatch_of_build B hB cfg state images output graph built]
  exact evaluateBuilt_execution_error graph output _ index message empty indexed failed

/-- Exact success characterization: the builder run succeeds with an empty
observer array, its own output reference is accepted by `mkIdx`,
`compileChecked` succeeds on the built graph and the evaluation inputs, and
the rows are decoded from the context of that result. -/
theorem evaluateBatch_ok_iff (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (rows : Fin B → ModernTop1.ScoreRow) :
    evaluateBatch B hB cfg state images = .ok rows ↔
      ∃ (output : GraphM.Var [B, 10])
        (graph : GraphM.StateWith Binary32 Unit
          (ModernShakeClassifier.classifierInputs B hB cfg)),
        designatedBuild B hB cfg = .ok (output, graph) ∧
        graph.bufferUpdates.size = 0 ∧
        ∃ (index : Idx (ModernShakeClassifier.classifierInputs B hB cfg ++ graph.nodeShapes)
            [B, 10])
          (compiled : Runtime.Autograd.TypedGraph.Compiled Binary32
            (ModernShakeClassifier.classifierInputs B hB cfg) graph.nodeShapes),
          GraphM.mkIdx (Γ := ModernShakeClassifier.classifierInputs B hB cfg)
            graph.nodeShapes output = .ok index ∧
          Runtime.Autograd.TypedGraph.compileChecked graph.data
            (evaluationInputs B hB cfg state images) () = .ok compiled ∧
          rows = decodedRow index compiled := by
  constructor
  · intro success
    cases built : designatedBuild B hB cfg with
    | error message =>
        rw [evaluateBatch_builder_error B hB cfg state images message built] at success
        cases success
    | ok result =>
        obtain ⟨output, graph⟩ := result
        rw [evaluateBatch_of_build B hB cfg state images output graph built] at success
        exact ⟨output, graph, rfl, evaluateBuilt_ok graph output _ rows success⟩
  · rintro ⟨output, graph, built, empty, index, compiled, indexed, checked, rfl⟩
    rw [evaluateBatch_of_build B hB cfg state images output graph built]
    exact evaluateBuilt_success graph output _ index compiled empty indexed checked

/-- On success, the existing batch adapter applied to the built graph, its
converted output reference and the evaluation inputs returns the slices of
that graph's evaluated output, and every returned row is the decoded slice
with the same index. Generic batch theorems then apply to that adapter
result. -/
theorem evaluateBatch_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (rows : Fin B → ModernTop1.ScoreRow)
    (success : evaluateBatch B hB cfg state images = .ok rows) :
    ∃ (output : GraphM.Var [B, 10])
      (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
      (index : Idx (ModernShakeClassifier.classifierInputs B hB cfg ++ graph.nodeShapes)
        [B, 10]),
      designatedBuild B hB cfg = .ok (output, graph) ∧
      graph.bufferUpdates.size = 0 ∧
      GraphM.mkIdx (Γ := ModernShakeClassifier.classifierInputs B hB cfg)
        graph.nodeShapes output = .ok index ∧
      ModernGraphBatchScores.rows (B := B) (classes := 10) graph.data index
          (evaluationInputs B hB cfg state images) () =
        .ok (TorchLean.Tensor.unstack
          (getIdx (Proofs.Autograd.Algebra.GraphData.eval graph.data
            (evaluationInputs B hB cfg state images) ()) index)) ∧
      ∀ row : Fin B, rows row = ModernBinaryTop1.tensorRow
        (evaluatedRow graph.data index (evaluationInputs B hB cfg state images) row) := by
  obtain ⟨output, graph, built, empty, index, compiled, indexed, checked, rfl⟩ :=
    (evaluateBatch_ok_iff B hB cfg state images rows).mp success
  exact ⟨output, graph, index, built, empty, indexed,
    batchRows_of_compileChecked graph.data index _ compiled checked,
    fun row => decodedRow_eq_evaluatedRow graph.data index _ compiled checked row⟩

/-- Top1 on the produced rows. For a row of the built graph's evaluated
output whose ten binary32 scores are finite, the pinned argmax on that binary
row and the existing Top1 decision on the produced row select the same class.
A row with a NaN or an infinity is reported as `nonfinite`. -/
theorem evaluateBatch_top1 (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32
      (ModernShakeConvolution.inputShape B 3 ModernShakeClassifier.size32))
    (rows : Fin B → ModernTop1.ScoreRow)
    (success : evaluateBatch B hB cfg state images = .ok rows) :
    ∃ (output : GraphM.Var [B, 10])
      (graph : GraphM.StateWith Binary32 Unit (ModernShakeClassifier.classifierInputs B hB cfg))
      (index : Idx (ModernShakeClassifier.classifierInputs B hB cfg ++ graph.nodeShapes)
        [B, 10]),
      designatedBuild B hB cfg = .ok (output, graph) ∧
      GraphM.mkIdx (Γ := ModernShakeClassifier.classifierInputs B hB cfg)
        graph.nodeShapes output = .ok index ∧
      ∀ row : Fin B,
        (∀ decoded : Array ℚ,
          ModernBinaryTop1.decodeScores
              (Tensor.to (evaluatedRow graph.data index
                (evaluationInputs B hB cfg state images) row) (Array Binary32)) =
            some decoded →
          ∃ selected : Fin 10,
            Metrics.argmax? (evaluatedRow graph.data index
                (evaluationInputs B hB cfg state images) row) = some selected ∧
              ModernTop1.rowTop1 (rows row) = .ok selected) ∧
        (ModernBinaryTop1.decodeScores
            (Tensor.to (evaluatedRow graph.data index
              (evaluationInputs B hB cfg state images) row) (Array Binary32)) = none →
          ModernTop1.rowTop1 (rows row) = .error .nonfinite) := by
  obtain ⟨output, graph, index, built, _, indexed, _, rowsEq⟩ :=
    evaluateBatch_success B hB cfg state images rows success
  refine ⟨output, graph, index, built, indexed, fun row => ⟨?_, ?_⟩⟩
  · intro decoded finite
    rw [rowsEq row]
    exact ModernBinaryTop1.tensorRow_top1 _ finite
  · intro nonfinite
    rw [rowsEq row]
    exact ModernBinaryTop1.rowTop1_scoreRow_of_none nonfinite

end ModernClassifierEvaluation
