import ModernClassifierObjective

/-!
The designated classifier's recorded training-mode buffer observers, applied in order to an
immutable classifier state value.

**Library objects.** An observer is the library's own closure type
`Runtime.Autograd.TypedGraph.GraphM.BufferUpdate α`
(`(∀ {s}, Nat → IO (Tensor α s)) → (∀ {s}, Nat → IO (Tensor α s)) →
IO (Array (Nat × SomeTensor α))`, pinned TorchLean `TypedGraph/GraphM/Core.lean:80`). Its first
argument reads current state (`getState`), its second reads the recorded values of one forward
execution (`getValue`); it returns the writes `(id, value)` it requests. The closures registered
by the typed-graph `Ops.updateBuffers?` hook (`Torch/Core/Trainer/GraphOps.lean:43-61`) read every
state reference of their layer with `getState`, then the layer input with `getValue`, call the
layer's update, and return one write per state reference, in reference order. Registering a
closure executes nothing.

**Transcribed trainer step.** After `compileChecked`, the library graph trainer's
`runCompiled` (`Torch/Core/Trainer/Graph.lean:70-100`) defines

- `getValue id`: `compiled.context.values[id]?`, failing with "missing recorded value", then a
  shape check failing with "recorded shape mismatch";
- `getParameter id`: `parameterSlots[id]?`, failing with "expected a state reference";
- `getState id`: the slot's current value, then a shape check failing with "state shape
  mismatch";

and runs, for each observer in registration order, the observer, and then for each returned
`(id, value)` in order: `getParameter id`, and `unless requiresGrad`, the slot's
`AnyParam.set`, which checks the shape and fails with
"torch: param update shape mismatch (expected …, got …)" (`Torch/Core/Types.lean:353-361`).
A write to an existing trainable slot is therefore skipped before any shape check.

This module transcribes that step for an immutable state value:

- `readState state` is `getState` over the positions of `state` (`slotValue?` is the analogue
  of `parameterSlots[id]?` followed by `AnyParam.get`, which returns
  `SomeTensor.ofTensor` of the slot's value); `readRecorded values` is `getValue` over the
  supplied recorded array, with the same lookups, checks and messages.
- `writeAt flags value index target` is one returned write: a missing position fails with the
  library's message; a position whose flag is `true` is returned unchanged; otherwise the shape
  is checked with `AnyParam.set`'s message and the position is replaced.
- `applyWrites` applies one observer's writes in array order and stops at the first failure;
  `applyWriteLists` applies the write lists of consecutive observers in order.
- `observerStep` invokes one observer with `readState current` and `readRecorded values`, so the
  whole invocation reads the state left by all earlier observers and the fixed recorded values;
  the returned writes are applied only after the invocation has returned
  (`observerStep_eq`). `runObservers` threads the state through the observers in order
  (`runObservers_cons`). `applyObservers` first requires one flag per state position, with the
  message of `Module.Objective.create`; flags are read by position, as in
  `ParamList.ofPackWithRequiresGrad`.

The IO results are records whose proofs are built by this implementation: `ObserverStep` (one
observer's returned writes and the state after them) and `ObserverRun` (one returned write list
per observer, and the final state, with `applyWriteLists flags before writes = .ok after`).
These records carry invariants; a bare inhabitant is not a certificate that any closure was
executed or returned its write lists. Failures are thrown as `IO.userError` with the library's
messages; nothing is truncated or dropped.

**Classifier.** `classifierObservers objective` instantiates the transcription with
`objective.graph.bufferUpdates` (`ObjectiveResult.observers`), the recorded values
`objective.compiled.context.values` of the objective's single checked compilation, the state
prefix `classifierStart objective` of `objective.compiled.inputs` (the library's
`TensorPack.split`) and the actual flags `ModernShakeClassifier.classifierRequiresGrad`. It takes
no other argument. `observeClassifier` runs `lossAndDirections` and, on success, the observers
through the pinned `MonadAttach.attach`, and returns `ClassifierObserved`, which keeps the
objective, its success equation, the run, and `returned`: the run is a possible successful return
(`MonadAttach.CanReturn` of the pinned `IO`, `Init/System/ST.lean:119-123`) of the actual
`classifierObservers objective` action. `ClassifierObserved` is the classifier specialization of
`ObservedRecord`, which, like the Objective's `ObjectiveRecord`, is declared over abstract shape
lists and an abstract computation.

**Proved here.** Read and write characterizations (`slotValue?_get`, `slotValue?_none`,
`writeAt_skip`, `writeAt_missing`, `writeAt_mismatch`, `writeAt_target`, `writeAt_other`); every
successful write, write list and observer sequence keeps every position whose flag is `true`
(`writeAt_retained`, `applyWrites_retained`, `applyWriteLists_retained`,
`ObserverRun.trainable_get`); composition equations of the IO application; on a successful
`lossAndDirections`, the observers are the builder's registered closures, the recorded values are
the shape-erased pure evaluation of the built graph on the supplied inputs
(`compileChecked_context`), the starting state is the supplied `state`
(`objectiveInputPack_split`) and the flag count is correct (`classifierInputs_of_success`); hence
after any observer run the classifier state equals the supplied state at every trainable
position (`classifier_trainable_retained`, `ClassifierObserved.trainable`). Possible returns of
the pinned `IO`, by unfolding `EST` (`canReturn_io_iff`, `canReturn_io_pure`,
`canReturn_io_pure_self`, `canReturn_io_throw`, `canReturn_io_bind`); every possible return of the
application unrolls into the actual observers' possible returns and in-order applications of
their write lists (`ReturnedRun`, `runObservers_returned`, `applyObservers_returned`); from a
`ClassifierObserved` record alone, that unrolling starts at the supplied state and reads the
recorded forward values of the same compilation (`ClassifierObserved.returned_run`).

**Strength of `returned`.** It is a logical possible-return fact about the Lean definitions of the
actions: some world token makes the action return `.ok run`. It is not evidence of a realized or
historical execution or authentication, not uniqueness of the run, not success from every world
token or on other inputs, and not agreement of compiled or native code with the definitions.
It excludes runs that the actual callbacks cannot return; it does not describe what the classifier's registered callbacks
compute (hook, sequence and BatchNorm contracts are separate work).

**Scope.** This is a directly designated immutable application, not the library's mutable,
alias-aware `ParamList` trainer: slots are independent positions here, while two library slots
may share storage; and a library failure leaves earlier writes in mutable storage, whereas here a
failure returns no state. No equality with that trainer, no storage-alias property and no
agreement with native, GPU or PyTorch execution is asserted. The objective's compiled reverse and
directions are not recomputed from the updated state. `Seq.updateBuffers`, which reruns forwards,
is not used. Nothing here guarantees success from every world token, the content of any closure's
writes beyond the library's IO definitions, BatchNorm numerics, an optimizer step, an
initialized protocol, a schedule, randomness or a complete training step.
-/

namespace ModernClassifierObservers

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective

/-! ### The library's failure messages -/

/-- `runCompiled`'s `getParameter` failure. -/
def missingStateMessage : String :=
  "typed graph buffer update: expected a state reference"

/-- `runCompiled`'s `getState` shape failure. -/
def stateShapeMessage : String :=
  "typed graph buffer update: state shape mismatch"

/-- `runCompiled`'s `getValue` lookup failure. -/
def missingRecordedMessage : String :=
  "typed graph buffer update: missing recorded value"

/-- `runCompiled`'s `getValue` shape failure. -/
def recordedShapeMessage : String :=
  "typed graph buffer update: recorded shape mismatch"

/-- `AnyParam.ofParam`'s `set` shape failure. -/
def writeShapeMessage (expected got : Shape) : String :=
  s!"torch: param update shape mismatch " ++
    s!"(expected {Spec.Shape.pretty expected}, got {Spec.Shape.pretty got})"

/-- `Module.Objective.create`'s flag-count failure. -/
def flagCountMessage (expected got : Nat) : String :=
  s!"objective: expected {expected} requiresGrad flags, got {got}"

/-! ### Reads -/

/-- Position `id` of a state pack, shape-erased, or `none` past its end. -/
def slotValue? {α : Type} [TorchLean.Storage α] :
    {ss : List Shape} → TorchLean.TensorPack α ss → Nat → Option (Spec.SomeTensor α)
  | [], .nil, _ => none
  | _ :: _, .cons x _, 0 => some (Spec.SomeTensor.ofTensor x)
  | _ :: _, .cons _ rest, n + 1 => slotValue? rest n

/-- An existing position reads as its own tensor. -/
theorem slotValue?_get {α : Type} [TorchLean.Storage α] :
    {ss : List Shape} → (xs : TorchLean.TensorPack α ss) → (i : Nat) → (hi : i < ss.length) →
      slotValue? xs i = some (Spec.SomeTensor.ofTensor (xs.get ⟨i, hi⟩))
  | [], .nil, i, hi => absurd hi (Nat.not_lt_zero i)
  | _ :: _, .cons _ _, 0, _ => rfl
  | _ :: _, .cons _ rest, i + 1, hi => slotValue?_get rest i (Nat.lt_of_succ_lt_succ hi)

/-- A position past the end reads as missing. -/
theorem slotValue?_none {α : Type} [TorchLean.Storage α] :
    {ss : List Shape} → (xs : TorchLean.TensorPack α ss) → (i : Nat) → ss.length ≤ i →
      slotValue? xs i = none
  | [], .nil, _, _ => rfl
  | _ :: _, .cons _ _, 0, h => by
      exact absurd h (Nat.not_succ_le_zero _)
  | _ :: _, .cons _ rest, i + 1, h =>
      slotValue?_none rest i (by simp only [List.length_cons] at h; omega)

/-- The trainer's `getState` against an immutable state: the position must exist and have the
requested shape. -/
def readState {α : Type} [TorchLean.Storage α] {ss : List Shape}
    (state : TorchLean.TensorPack α ss) {s : Shape} (id : Nat) : IO (TorchLean.Tensor α s) :=
  match slotValue? state id with
  | none => throw (IO.userError missingStateMessage)
  | some value =>
      if h : value.shape = s then pure (value.cast h)
      else throw (IO.userError stateShapeMessage)

/-- The trainer's `getValue` against recorded values: the entry must exist and have the requested
shape. -/
def readRecorded {α : Type} [TorchLean.Storage α] (values : Array (Spec.SomeTensor α))
    {s : Shape} (id : Nat) : IO (TorchLean.Tensor α s) :=
  match values[id]? with
  | none => throw (IO.userError missingRecordedMessage)
  | some value =>
      if h : value.shape = s then pure (value.cast h)
      else throw (IO.userError recordedShapeMessage)

/-! ### Sequencing of checked results -/

/-- Continue after a success; keep the first failure unchanged. -/
def okThen {β γ : Type} (result : Except String β) (next : β → Except String γ) :
    Except String γ :=
  match result with
  | .ok value => next value
  | .error message => .error message

theorem okThen_ok {β γ : Type} (value : β) (next : β → Except String γ) :
    okThen (.ok value) next = next value :=
  rfl

theorem okThen_error {β γ : Type} (message : String) (next : β → Except String γ) :
    okThen (.error message) next = .error message :=
  rfl

theorem okThen_eq_ok {β γ : Type} {result : Except String β} {next : β → Except String γ}
    {final : γ} (h : okThen result next = .ok final) :
    ∃ value, result = .ok value ∧ next value = .ok final := by
  cases result with
  | ok value => exact ⟨value, rfl, h⟩
  | error message =>
      have impossible : (Except.error message : Except String γ) = .ok final := h
      cases impossible

/-! ### One returned write -/

/-- One returned write of `value` to position `target`, counted from the head of the pack, whose
flag is read at position `index + target`. A missing position fails; a position flagged `true`
is skipped before any shape check; otherwise the shape is checked and the position replaced. -/
def writeAt {α : Type} [TorchLean.Storage α] (flags : Array Bool) (value : Spec.SomeTensor α) :
    {ss : List Shape} → Nat → Nat → TorchLean.TensorPack α ss →
      Except String (TorchLean.TensorPack α ss)
  | [], _, _, .nil => .error missingStateMessage
  | shape :: _, index, 0, .cons current rest =>
      if flags[index]? = some true then .ok (.cons current rest)
      else if h : value.shape = shape then .ok (.cons (value.cast h) rest)
      else .error (writeShapeMessage shape value.shape)
  | _ :: _, index, target + 1, .cons current rest =>
      okThen (writeAt flags value (index + 1) target rest) fun rest' => .ok (.cons current rest')

theorem writeAt_nil {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) (index target : Nat) :
    writeAt flags value index target (TorchLean.TensorPack.nil (α := α)) =
      .error missingStateMessage := by
  first
    | rfl
    | simp only [writeAt]

theorem writeAt_zero {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) {shape : Shape} {ss : List Shape} (index : Nat)
    (current : TorchLean.Tensor α shape) (rest : TorchLean.TensorPack α ss) :
    writeAt flags value index 0 (.cons current rest) =
      if flags[index]? = some true then .ok (.cons current rest)
      else if h : value.shape = shape then .ok (.cons (value.cast h) rest)
      else .error (writeShapeMessage shape value.shape) := by
  rfl

theorem writeAt_succ {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) {shape : Shape} {ss : List Shape} (index target : Nat)
    (current : TorchLean.Tensor α shape) (rest : TorchLean.TensorPack α ss) :
    writeAt flags value index (target + 1) (.cons current rest) =
      okThen (writeAt flags value (index + 1) target rest) fun rest' =>
        .ok (.cons current rest') := by
  rfl

/-! ### Positions flagged `true` are retained -/

/-- `ys` keeps the tensor of `xs` at every position whose flag, read from position `index`
onward, is `true`. -/
def Retained {α : Type} [TorchLean.Storage α] (flags : Array Bool) :
    {ss : List Shape} → Nat → TorchLean.TensorPack α ss → TorchLean.TensorPack α ss → Prop
  | [], _, .nil, .nil => True
  | _ :: _, index, .cons x xs, .cons y ys =>
      (flags[index]? = some true → y = x) ∧ Retained flags (index + 1) xs ys

theorem retained_refl {α : Type} [TorchLean.Storage α] (flags : Array Bool) :
    {ss : List Shape} → (index : Nat) → (xs : TorchLean.TensorPack α ss) →
      Retained flags index xs xs
  | [], _, .nil => trivial
  | _ :: _, index, .cons _ xs => ⟨fun _ => rfl, retained_refl flags (index + 1) xs⟩

theorem retained_trans {α : Type} [TorchLean.Storage α] (flags : Array Bool) :
    {ss : List Shape} → (index : Nat) → (xs ys zs : TorchLean.TensorPack α ss) →
      Retained flags index xs ys → Retained flags index ys zs → Retained flags index xs zs
  | [], _, .nil, .nil, .nil, _, _ => trivial
  | _ :: _, index, .cons _ xs, .cons _ ys, .cons _ zs, hxy, hyz =>
      ⟨fun t => (And.left hyz t).trans (And.left hxy t),
        retained_trans flags (index + 1) xs ys zs (And.right hxy) (And.right hyz)⟩

/-- Positional reading: at every position `i` whose flag `index + i` is `true`, `ys` has the
tensor of `xs`. -/
theorem retained_get {α : Type} [TorchLean.Storage α] (flags : Array Bool) :
    {ss : List Shape} → (index : Nat) → (xs ys : TorchLean.TensorPack α ss) →
      Retained flags index xs ys → (i : Nat) → (hi : i < ss.length) →
      flags[index + i]? = some true → ys.get ⟨i, hi⟩ = xs.get ⟨i, hi⟩
  | [], _, .nil, .nil, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, index, .cons _ _, .cons _ _, h, 0, _, trainable => by
      have trainable' : flags[index]? = some true := trainable
      exact And.left h trainable'
  | _ :: _, index, .cons _ xs, .cons _ ys, h, i + 1, hi, trainable =>
      retained_get flags (index + 1) xs ys (And.right h) i (Nat.lt_of_succ_lt_succ hi)
        (by rw [show index + 1 + i = index + (i + 1) by omega]; exact trainable)

/-! ### Characterization of one write -/

/-- A successful write keeps every position flagged `true`. -/
theorem writeAt_retained {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs ys : TorchLean.TensorPack α ss) →
      writeAt flags value index target xs = .ok ys → Retained flags index xs ys
  | [], index, target, .nil, ys, h => by
      rw [writeAt_nil] at h
      cases h
  | shape :: _, index, 0, .cons current rest, ys, h => by
      rw [writeAt_zero] at h
      by_cases trainable : flags[index]? = some true
      · rw [ite_eq_left trainable] at h
        have same : TorchLean.TensorPack.cons current rest = ys := Except.ok.inj h
        subst same
        exact retained_refl flags index _
      · rw [ite_eq_right trainable] at h
        by_cases hs : value.shape = shape
        · rw [dite_eq_left hs] at h
          have same : TorchLean.TensorPack.cons (value.cast hs) rest = ys := Except.ok.inj h
          subst same
          exact ⟨fun t => absurd t trainable, retained_refl flags (index + 1) rest⟩
        · rw [dite_eq_right hs] at h
          cases h
  | _ :: _, index, target + 1, .cons current rest, ys, h => by
      rw [writeAt_succ] at h
      obtain ⟨rest', hrest, hys⟩ := okThen_eq_ok h
      have same : TorchLean.TensorPack.cons current rest' = ys := Except.ok.inj hys
      subst same
      exact ⟨fun _ => rfl, writeAt_retained flags value (index + 1) target rest rest' hrest⟩

/-- A write to an existing position flagged `true` is skipped, whatever the value's shape. -/
theorem writeAt_skip {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs : TorchLean.TensorPack α ss) →
      target < ss.length → flags[index + target]? = some true →
      writeAt flags value index target xs = .ok xs
  | [], _, target, .nil, hlt, _ => absurd hlt (Nat.not_lt_zero target)
  | _ :: _, index, 0, .cons current rest, _, trainable => by
      have trainable' : flags[index]? = some true := trainable
      rw [writeAt_zero, ite_eq_left trainable']
  | _ :: _, index, target + 1, .cons current rest, hlt, trainable => by
      have hrest := writeAt_skip flags value (index + 1) target rest
        (Nat.lt_of_succ_lt_succ hlt)
        (by rw [show index + 1 + target = index + (target + 1) by omega]; exact trainable)
      rw [writeAt_succ, hrest]
      exact okThen_ok rest _

/-- A write to a missing position fails with the library's message. -/
theorem writeAt_missing {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs : TorchLean.TensorPack α ss) →
      ss.length ≤ target → writeAt flags value index target xs = .error missingStateMessage
  | [], index, target, .nil, _ => writeAt_nil flags value index target
  | _ :: _, _, 0, .cons _ _, hle => by
      exact absurd hle (Nat.not_succ_le_zero _)
  | _ :: _, index, target + 1, .cons current rest, hle => by
      have hrest := writeAt_missing flags value (index + 1) target rest
        (by simp only [List.length_cons] at hle; omega)
      rw [writeAt_succ, hrest]
      exact okThen_error missingStateMessage _

/-- A write of the wrong shape to an existing position not flagged `true` fails with
`AnyParam.set`'s message. -/
theorem writeAt_mismatch {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs : TorchLean.TensorPack α ss) →
      (hlt : target < ss.length) → flags[index + target]? ≠ some true →
      value.shape ≠ ss.get ⟨target, hlt⟩ →
      writeAt flags value index target xs =
        .error (writeShapeMessage (ss.get ⟨target, hlt⟩) value.shape)
  | [], _, target, .nil, hlt, _, _ => absurd hlt (Nat.not_lt_zero target)
  | shape :: _, index, 0, .cons current rest, _, frozen, mismatch => by
      have frozen' : flags[index]? ≠ some true := frozen
      have mismatch' : value.shape ≠ shape := mismatch
      show writeAt flags value index 0 (.cons current rest) =
        .error (writeShapeMessage shape value.shape)
      rw [writeAt_zero, ite_eq_right frozen', dite_eq_right mismatch']
  | _ :: _, index, target + 1, .cons current rest, hlt, frozen, mismatch => by
      have hrest := writeAt_mismatch flags value (index + 1) target rest
        (Nat.lt_of_succ_lt_succ hlt)
        (by rw [show index + 1 + target = index + (target + 1) by omega]; exact frozen)
        mismatch
      rw [writeAt_succ, hrest]
      exact okThen_error _ _

/-- After a successful write to a position not flagged `true`, that position holds exactly the
written value (shape and tensor). -/
theorem writeAt_target {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs ys : TorchLean.TensorPack α ss) →
      writeAt flags value index target xs = .ok ys → (hlt : target < ss.length) →
      flags[index + target]? ≠ some true →
      Spec.SomeTensor.ofTensor (ys.get ⟨target, hlt⟩) = value
  | [], _, target, .nil, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero target)
  | shape :: _, index, 0, .cons current rest, ys, h, _, frozen => by
      have frozen' : flags[index]? ≠ some true := frozen
      rw [writeAt_zero, ite_eq_right frozen'] at h
      by_cases hs : value.shape = shape
      · rw [dite_eq_left hs] at h
        have same : TorchLean.TensorPack.cons (value.cast hs) rest = ys := Except.ok.inj h
        subst same
        exact Spec.SomeTensor.ofTensor_cast value hs
      · rw [dite_eq_right hs] at h
        cases h
  | _ :: _, index, target + 1, .cons current rest, ys, h, hlt, frozen => by
      rw [writeAt_succ] at h
      obtain ⟨rest', hrest, hys⟩ := okThen_eq_ok h
      have same : TorchLean.TensorPack.cons current rest' = ys := Except.ok.inj hys
      subst same
      exact writeAt_target flags value (index + 1) target rest rest' hrest
        (Nat.lt_of_succ_lt_succ hlt)
        (by rw [show index + 1 + target = index + (target + 1) by omega]; exact frozen)

/-- A successful write changes no other position. -/
theorem writeAt_other {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (value : Spec.SomeTensor α) :
    {ss : List Shape} → (index target : Nat) → (xs ys : TorchLean.TensorPack α ss) →
      writeAt flags value index target xs = .ok ys → (i : Nat) → (hi : i < ss.length) →
      i ≠ target → ys.get ⟨i, hi⟩ = xs.get ⟨i, hi⟩
  | [], _, _, .nil, _, _, i, hi, _ => absurd hi (Nat.not_lt_zero i)
  | _ :: _, _, 0, .cons _ _, _, _, 0, _, different => absurd rfl different
  | shape :: _, index, 0, .cons current rest, ys, h, _ + 1, _, _ => by
      rw [writeAt_zero] at h
      by_cases trainable : flags[index]? = some true
      · rw [ite_eq_left trainable] at h
        have same : TorchLean.TensorPack.cons current rest = ys := Except.ok.inj h
        subst same
        rfl
      · rw [ite_eq_right trainable] at h
        by_cases hs : value.shape = shape
        · rw [dite_eq_left hs] at h
          have same : TorchLean.TensorPack.cons (value.cast hs) rest = ys := Except.ok.inj h
          subst same
          rfl
        · rw [dite_eq_right hs] at h
          cases h
  | _ :: _, index, target + 1, .cons current rest, ys, h, 0, _, _ => by
      rw [writeAt_succ] at h
      obtain ⟨rest', _, hys⟩ := okThen_eq_ok h
      have same : TorchLean.TensorPack.cons current rest' = ys := Except.ok.inj hys
      subst same
      rfl
  | _ :: _, index, target + 1, .cons current rest, ys, h, i + 1, hi, different => by
      rw [writeAt_succ] at h
      obtain ⟨rest', hrest, hys⟩ := okThen_eq_ok h
      have same : TorchLean.TensorPack.cons current rest' = ys := Except.ok.inj hys
      subst same
      exact writeAt_other flags value (index + 1) target rest rest' hrest i
        (Nat.lt_of_succ_lt_succ hi) (fun e => different (congrArg (· + 1) e))

/-! ### Write lists and their sequential composition -/

/-- One observer's returned writes, applied in array order from position zero; the first failure
is returned. -/
def applyWrites {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape} :
    TorchLean.TensorPack α ss → List (Nat × Spec.SomeTensor α) →
      Except String (TorchLean.TensorPack α ss)
  | state, [] => .ok state
  | state, write :: rest =>
      okThen (writeAt flags write.2 0 write.1 state) fun next => applyWrites flags next rest

theorem applyWrites_nil {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape}
    (state : TorchLean.TensorPack α ss) :
    applyWrites flags state [] = .ok state := by
  rfl

theorem applyWrites_cons {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (state : TorchLean.TensorPack α ss) (write : Nat × Spec.SomeTensor α)
    (rest : List (Nat × Spec.SomeTensor α)) :
    applyWrites flags state (write :: rest) =
      okThen (writeAt flags write.2 0 write.1 state) fun next => applyWrites flags next rest := by
  rfl

/-- A successful write list keeps every position flagged `true`. -/
theorem applyWrites_retained {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (writes : List (Nat × Spec.SomeTensor α)) :
    ∀ (xs ys : TorchLean.TensorPack α ss), applyWrites flags xs writes = .ok ys →
      Retained flags 0 xs ys := by
  induction writes with
  | nil =>
      intro xs ys h
      rw [applyWrites_nil] at h
      have same : xs = ys := Except.ok.inj h
      subst same
      exact retained_refl flags 0 xs
  | cons write rest ih =>
      intro xs ys h
      rw [applyWrites_cons] at h
      obtain ⟨next, hwrite, hrest⟩ := okThen_eq_ok h
      exact retained_trans flags 0 xs next ys
        (writeAt_retained flags write.2 0 write.1 xs next hwrite) (ih next ys hrest)

/-- The write lists of consecutive observers, each applied to the state left by the previous
ones; the first failure is returned. -/
def applyWriteLists {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape} :
    TorchLean.TensorPack α ss → List (Array (Nat × Spec.SomeTensor α)) →
      Except String (TorchLean.TensorPack α ss)
  | state, [] => .ok state
  | state, writes :: rest =>
      okThen (applyWrites flags state writes.toList) fun next => applyWriteLists flags next rest

theorem applyWriteLists_nil {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (state : TorchLean.TensorPack α ss) :
    applyWriteLists flags state [] = .ok state := by
  rfl

theorem applyWriteLists_cons {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (state : TorchLean.TensorPack α ss)
    (writes : Array (Nat × Spec.SomeTensor α)) (rest : List (Array (Nat × Spec.SomeTensor α))) :
    applyWriteLists flags state (writes :: rest) =
      okThen (applyWrites flags state writes.toList) fun next =>
        applyWriteLists flags next rest := by
  rfl

/-- Sequential composition: after the first list succeeds, the rest start from its result. -/
theorem applyWriteLists_cons_of_ok {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (state next : TorchLean.TensorPack α ss)
    (writes : Array (Nat × Spec.SomeTensor α)) (rest : List (Array (Nat × Spec.SomeTensor α)))
    (h : applyWrites flags state writes.toList = .ok next) :
    applyWriteLists flags state (writes :: rest) = applyWriteLists flags next rest := by
  rw [applyWriteLists_cons, h]
  exact okThen_ok next _

/-- Successful write lists of any number of observers keep every position flagged `true`. -/
theorem applyWriteLists_retained {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (lists : List (Array (Nat × Spec.SomeTensor α))) :
    ∀ (xs ys : TorchLean.TensorPack α ss), applyWriteLists flags xs lists = .ok ys →
      Retained flags 0 xs ys := by
  induction lists with
  | nil =>
      intro xs ys h
      rw [applyWriteLists_nil] at h
      have same : xs = ys := Except.ok.inj h
      subst same
      exact retained_refl flags 0 xs
  | cons writes rest ih =>
      intro xs ys h
      rw [applyWriteLists_cons] at h
      obtain ⟨next, hwrites, hrest⟩ := okThen_eq_ok h
      exact retained_trans flags 0 xs next ys
        (applyWrites_retained flags writes.toList xs next hwrites) (ih next ys hrest)

/-! ### Records built by the IO application -/

/-- A write list and the state after applying it, in order, to `current`. Inside `observerStep`,
`applyReturned` builds one from the list the invoked observer returned; the type itself does not
record which observer, if any, returned the list (that relation is `ReturnedRun`). -/
structure ObserverStep {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape}
    (current : TorchLean.TensorPack α ss) where
  /-- A write list; in `observerStep`, the list the invoked observer returned. -/
  writes : Array (Nat × Spec.SomeTensor α)
  /-- The state after those writes. -/
  next : TorchLean.TensorPack α ss
  /-- `next` is exactly the in-order application of `writes` to `current`. -/
  applied : applyWrites flags current writes.toList = .ok next

/-- A run record over `observers` from `before`: one write list per observer, in order, and the
state after applying all of them. The type relates the lists to the observers only by their
number. `runObservers` builds it from the lists the observers returned; that connection is not
carried by this type but by `ReturnedRun`, for every possible return of the action
(`runObservers_returned`, `applyObservers_returned`). A bare inhabitant may carry arbitrary
lists; only the write rule constrains their effect (positions flagged `true` keep their
tensors). -/
structure ObserverRun {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape}
    (observers : List (GraphM.BufferUpdate α)) (before : TorchLean.TensorPack α ss) where
  /-- One write list per observer, in observer order. -/
  writes : List (Array (Nat × Spec.SomeTensor α))
  /-- One write list per observer. -/
  writes_length : writes.length = observers.length
  /-- The state after every returned write. -/
  after : TorchLean.TensorPack α ss
  /-- `after` is exactly the in-order application of the write lists to `before`. -/
  applied : applyWriteLists flags before writes = .ok after

/-- The run of no observers. -/
def ObserverRun.done {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape}
    (current : TorchLean.TensorPack α ss) :
    ObserverRun flags ([] : List (GraphM.BufferUpdate α)) current where
  writes := []
  writes_length := rfl
  after := current
  applied := applyWriteLists_nil flags current

/-- One observer step followed by a run of the remaining observers from the step's result. -/
def ObserverRun.cons {α : Type} [TorchLean.Storage α] {flags : Array Bool} {ss : List Shape}
    {observer : GraphM.BufferUpdate α} {rest : List (GraphM.BufferUpdate α)}
    {current : TorchLean.TensorPack α ss} (step : ObserverStep flags current)
    (tail : ObserverRun flags rest step.next) : ObserverRun flags (observer :: rest) current where
  writes := step.writes :: tail.writes
  writes_length := congrArg (· + 1) tail.writes_length
  after := tail.after
  applied := (applyWriteLists_cons_of_ok flags current step.next step.writes tail.writes
    step.applied).trans tail.applied

/-- Every run keeps every position flagged `true`. -/
theorem ObserverRun.retained {α : Type} [TorchLean.Storage α] {flags : Array Bool}
    {ss : List Shape} {observers : List (GraphM.BufferUpdate α)}
    {before : TorchLean.TensorPack α ss} (run : ObserverRun flags observers before) :
    Retained flags 0 before run.after :=
  applyWriteLists_retained flags run.writes before run.after run.applied

/-- Positional form: every position flagged `true` has its starting tensor after the run. -/
theorem ObserverRun.trainable_get {α : Type} [TorchLean.Storage α] {flags : Array Bool}
    {ss : List Shape} {observers : List (GraphM.BufferUpdate α)}
    {before : TorchLean.TensorPack α ss} (run : ObserverRun flags observers before) (i : Nat)
    (hi : i < ss.length) (trainable : flags[i]? = some true) :
    run.after.get ⟨i, hi⟩ = before.get ⟨i, hi⟩ :=
  retained_get flags 0 before run.after run.retained i hi
    (by rw [Nat.zero_add]; exact trainable)

/-! ### The IO application -/

/-- Apply the writes one observer returned to the state it read; a failure is thrown with the
library's message. -/
def applyReturned {α : Type} [TorchLean.Storage α] (flags : Array Bool) {ss : List Shape}
    (current : TorchLean.TensorPack α ss) (writes : Array (Nat × Spec.SomeTensor α)) :
    IO (ObserverStep flags current) :=
  match h : applyWrites flags current writes.toList with
  | .ok next => pure { writes := writes, next := next, applied := h }
  | .error message => throw (IO.userError message)

/-- One observer: invoke the library closure with the current state and the recorded values, then
apply the writes it returned. -/
def observerStep {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} (observer : GraphM.BufferUpdate α)
    (current : TorchLean.TensorPack α ss) : IO (ObserverStep flags current) :=
  observer (readState current) (readRecorded values) >>= applyReturned flags current

/-- The observers in order, each reading the state left by the previous ones and the same
recorded values. -/
def runObservers {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} :
    (observers : List (GraphM.BufferUpdate α)) → (current : TorchLean.TensorPack α ss) →
      IO (ObserverRun flags observers current)
  | [], current => pure (ObserverRun.done flags current)
  | observer :: rest, current =>
      observerStep flags values observer current >>= fun step =>
        runObservers flags values rest step.next >>= fun tail =>
          pure (ObserverRun.cons (observer := observer) step tail)

/-- The application: one flag per state position is required, then the observers in order. -/
def applyObservers {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape}
    (observers : Array (GraphM.BufferUpdate α)) (before : TorchLean.TensorPack α ss) :
    IO (ObserverRun flags observers.toList before) :=
  if flags.size = ss.length then runObservers flags values observers.toList before
  else throw (IO.userError (flagCountMessage ss.length flags.size))

/-! ### Symbolic IO equations -/

/-- The observer is invoked once, with readers of `current` and of the recorded values; its
writes are applied only to the list it returned, after it returned. -/
theorem observerStep_eq {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} (observer : GraphM.BufferUpdate α)
    (current : TorchLean.TensorPack α ss) :
    observerStep flags values observer current =
      observer (readState current) (readRecorded values) >>= applyReturned flags current :=
  rfl

theorem runObservers_nil {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape}
    (current : TorchLean.TensorPack α ss) :
    runObservers flags values [] current = pure (ObserverRun.done flags current) := by
  rfl

/-- Sequential composition: the first observer's step, then the remaining observers from its
resulting state. -/
theorem runObservers_cons {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} (observer : GraphM.BufferUpdate α)
    (rest : List (GraphM.BufferUpdate α)) (current : TorchLean.TensorPack α ss) :
    runObservers flags values (observer :: rest) current =
      observerStep flags values observer current >>= fun step =>
        runObservers flags values rest step.next >>= fun tail =>
          pure (ObserverRun.cons (observer := observer) step tail) := by
  rfl

/-- Successful returned writes give the step record of exactly those writes. -/
theorem applyReturned_of_ok {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (current next : TorchLean.TensorPack α ss)
    (writes : Array (Nat × Spec.SomeTensor α))
    (h : applyWrites flags current writes.toList = .ok next) :
    applyReturned flags current writes = pure { writes := writes, next := next, applied := h } := by
  unfold applyReturned
  split
  next next' h' =>
    have same : next' = next := Except.ok.inj (h'.symm.trans h)
    subst same
    rfl
  next message h' =>
    have impossible := h'.symm.trans h
    cases impossible

/-- A failing returned write is thrown with its message. -/
theorem applyReturned_of_error {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (current : TorchLean.TensorPack α ss)
    (writes : Array (Nat × Spec.SomeTensor α)) (message : String)
    (h : applyWrites flags current writes.toList = .error message) :
    applyReturned flags current writes = throw (IO.userError message) := by
  unfold applyReturned
  split
  next next' h' =>
    have impossible := h'.symm.trans h
    cases impossible
  next message' h' =>
    have same : message' = message := Except.error.inj (h'.symm.trans h)
    subst same
    rfl

theorem applyObservers_of_size {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape}
    (observers : Array (GraphM.BufferUpdate α)) (before : TorchLean.TensorPack α ss)
    (hsize : flags.size = ss.length) :
    applyObservers flags values observers before =
      runObservers flags values observers.toList before := by
  exact ite_eq_left hsize

theorem applyObservers_of_size_ne {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape}
    (observers : Array (GraphM.BufferUpdate α)) (before : TorchLean.TensorPack α ss)
    (hsize : flags.size ≠ ss.length) :
    applyObservers flags values observers before =
      throw (IO.userError (flagCountMessage ss.length flags.size)) := by
  exact ite_eq_right hsize

/-! ### Possible returns of IO actions

The pinned `IO` is `EIO IO.Error`, that is `EST IO.Error IO.RealWorld`, a function from a world
token `Void IO.RealWorld` to `EST.Out.ok a s'` or `EST.Out.error e s'`
(`Init/System/IO.lean:62,140`, `Init/System/ST.lean:68-91`). Its `MonadAttach` instance is the
`EST` one (`Init/System/IO.lean:99`, `Init/System/ST.lean:119-123`), with
`CanReturn x a := ∃ s s', x s = .ok a s'`. The lemmas below are proved by unfolding these
definitions. They describe the Lean definitions' possible successful returns: they are not
evidence that an execution happened, not uniqueness of the return, not success from every world
token or on other inputs, and not agreement of compiled or native code with the definitions. -/

/-- The pinned instance: `x` can return `a` when its `EST` function returns `.ok a` from some
world token. -/
theorem canReturn_io_iff {α : Type} (x : IO α) (a : α) :
    MonadAttach.CanReturn x a ↔ ∃ s s' : Void IO.RealWorld, x s = EST.Out.ok a s' :=
  Iff.rfl

/-- `pure a` can return `a`. -/
theorem canReturn_io_pure_self {α : Type} (a : α) : MonadAttach.CanReturn (pure a : IO α) a := by
  obtain ⟨s⟩ := (inferInstance : Nonempty (Void IO.RealWorld))
  exact ⟨s, s, rfl⟩

/-- `pure v` can return only `v`. -/
theorem canReturn_io_pure {α : Type} {v a : α} (h : MonadAttach.CanReturn (pure v : IO α) a) :
    a = v := by
  obtain ⟨s, s', hrun⟩ := h
  have hrun' : (EST.Out.ok v s : EST.Out IO.Error IO.RealWorld α) = EST.Out.ok a s' := hrun
  cases hrun'
  rfl

/-- `throw e` can return nothing. -/
theorem canReturn_io_throw {α : Type} {e : IO.Error} {a : α} :
    ¬ MonadAttach.CanReturn (throw e : IO α) a := by
  intro h
  obtain ⟨s, s', hrun⟩ := h
  have hrun' : (EST.Out.error e s : EST.Out IO.Error IO.RealWorld α) = EST.Out.ok a s' := hrun
  cases hrun'

/-- A possible return of `x >>= f` is a possible return of `f a` for some possible return `a` of
`x`. -/
theorem canReturn_io_bind {α β : Type} {x : IO α} {f : α → IO β} {b : β}
    (h : MonadAttach.CanReturn (x >>= f) b) :
    ∃ a, MonadAttach.CanReturn x a ∧ MonadAttach.CanReturn (f a) b := by
  obtain ⟨s, s', hrun⟩ := h
  change EST.bind x f s = EST.Out.ok b s' at hrun
  cases hx : x s with
  | ok a s₁ =>
      have hstep : EST.bind x f s = f a s₁ := by
        first
          | simp only [EST.bind, hx]
          | (unfold EST.bind; simp only [hx])
      exact ⟨a, ⟨s, s₁, hx⟩, ⟨s₁, s', hstep.symm.trans hrun⟩⟩
  | error e s₁ =>
      have hstep : EST.bind x f s = EST.Out.error e s₁ := by
        first
          | simp only [EST.bind, hx]
          | (unfold EST.bind; simp only [hx])
      rw [hstep] at hrun
      cases hrun

/-! ### Possible returns of the observer application -/

/-- `ReturnedRun flags values observers current writes after`: the observers, invoked in order
from `current`, can return the write lists `writes`, and applying them in order ends in `after`.
The `k`-th observer is the `k`-th element of `observers` itself, called with `readState` of the
state left by the earlier lists and with `readRecorded values`; its list is applied by
`applyWrites` (existence check, trainable guard, shape check) before the next observer is
called. Each step is a possible return (`MonadAttach.CanReturn`) of the pinned `IO`; nothing here
states uniqueness or a realized execution. -/
inductive ReturnedRun {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} :
    List (GraphM.BufferUpdate α) → TorchLean.TensorPack α ss →
      List (Array (Nat × Spec.SomeTensor α)) → TorchLean.TensorPack α ss → Prop
  /-- No observers: no write lists, and the state is unchanged. -/
  | nil (current : TorchLean.TensorPack α ss) : ReturnedRun flags values [] current [] current
  /-- The first observer can return `writes` when invoked on `current` and the recorded values;
  applying `writes` to `current` gives `next`; the remaining observers continue from `next`. -/
  | cons {observer : GraphM.BufferUpdate α} {rest : List (GraphM.BufferUpdate α)}
      {current next after : TorchLean.TensorPack α ss}
      {writes : Array (Nat × Spec.SomeTensor α)}
      {laterWrites : List (Array (Nat × Spec.SomeTensor α))} :
      MonadAttach.CanReturn (observer (readState current) (readRecorded values)) writes →
      applyWrites flags current writes.toList = .ok next →
      ReturnedRun flags values rest next laterWrites after →
      ReturnedRun flags values (observer :: rest) current (writes :: laterWrites) after

/-- Inversion of the first step. -/
theorem ReturnedRun.cons_inv {α : Type} [TorchLean.Storage α] {flags : Array Bool}
    {values : Array (Spec.SomeTensor α)} {ss : List Shape} {observer : GraphM.BufferUpdate α}
    {rest : List (GraphM.BufferUpdate α)} {current after : TorchLean.TensorPack α ss}
    {writes : Array (Nat × Spec.SomeTensor α)}
    {laterWrites : List (Array (Nat × Spec.SomeTensor α))}
    (h : ReturnedRun flags values (observer :: rest) current (writes :: laterWrites) after) :
    MonadAttach.CanReturn (observer (readState current) (readRecorded values)) writes ∧
      ∃ next, applyWrites flags current writes.toList = .ok next ∧
        ReturnedRun flags values rest next laterWrites after := by
  cases h with
  | cons hreturn happlied hrest => exact ⟨hreturn, _, happlied, hrest⟩

/-- Transport along equal recorded values and equal starting states. -/
theorem ReturnedRun.transport {α : Type} [TorchLean.Storage α] {flags : Array Bool}
    {values values' : Array (Spec.SomeTensor α)} {ss : List Shape}
    {observers : List (GraphM.BufferUpdate α)} {current current' : TorchLean.TensorPack α ss}
    {writes : List (Array (Nat × Spec.SomeTensor α))} {after : TorchLean.TensorPack α ss}
    (hvalues : values = values') (hcurrent : current = current')
    (h : ReturnedRun flags values observers current writes after) :
    ReturnedRun flags values' observers current' writes after := by
  subst hvalues
  subst hcurrent
  exact h

/-- A possible return of `applyReturned` records exactly the given write list, and that list
applies successfully to the state that was read. -/
theorem applyReturned_returned {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    {ss : List Shape} (current : TorchLean.TensorPack α ss)
    (writes : Array (Nat × Spec.SomeTensor α)) (step : ObserverStep flags current)
    (h : MonadAttach.CanReturn (applyReturned flags current writes) step) :
    step.writes = writes ∧ applyWrites flags current writes.toList = .ok step.next := by
  cases hw : applyWrites flags current writes.toList with
  | ok next =>
      rw [applyReturned_of_ok flags current next writes hw] at h
      have same := canReturn_io_pure h
      subst same
      exact ⟨rfl, rfl⟩
  | error message =>
      rw [applyReturned_of_error flags current writes message hw] at h
      exact absurd h canReturn_io_throw

/-- Unrolling: every possible return of `runObservers` is a sequence of possible returns of the
actual observers, each invoked on the state left by the earlier ones and the fixed recorded values,
with their write lists applied in order. -/
theorem runObservers_returned {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape} :
    (observers : List (GraphM.BufferUpdate α)) → (current : TorchLean.TensorPack α ss) →
      (run : ObserverRun flags observers current) →
      MonadAttach.CanReturn (runObservers flags values observers current) run →
      ReturnedRun flags values observers current run.writes run.after
  | [], current, run, h => by
      rw [runObservers_nil] at h
      have same := canReturn_io_pure h
      subst same
      exact ReturnedRun.nil current
  | observer :: rest, current, run, h => by
      rw [runObservers_cons] at h
      obtain ⟨step, hstep, htail⟩ := canReturn_io_bind h
      obtain ⟨tail, htailRun, hpure⟩ := canReturn_io_bind htail
      have same := canReturn_io_pure hpure
      subst same
      rw [observerStep_eq] at hstep
      obtain ⟨writes, hwrites, happly⟩ := canReturn_io_bind hstep
      obtain ⟨hstepWrites, hstepApplied⟩ := applyReturned_returned flags current writes step happly
      subst hstepWrites
      exact ReturnedRun.cons hwrites hstepApplied
        (runObservers_returned flags values rest step.next tail htailRun)

/-- Every possible return of the application had one flag per state position and unrolls into
the actual observers' possible returns (`runObservers_returned`). -/
theorem applyObservers_returned {α : Type} [TorchLean.Storage α] (flags : Array Bool)
    (values : Array (Spec.SomeTensor α)) {ss : List Shape}
    (observers : Array (GraphM.BufferUpdate α)) (before : TorchLean.TensorPack α ss)
    (run : ObserverRun flags observers.toList before)
    (h : MonadAttach.CanReturn (applyObservers flags values observers before) run) :
    flags.size = ss.length ∧
      ReturnedRun flags values observers.toList before run.writes run.after := by
  by_cases hsize : flags.size = ss.length
  · rw [applyObservers_of_size flags values observers before hsize] at h
    exact ⟨hsize, runObservers_returned flags values observers.toList before run h⟩
  · rw [applyObservers_of_size_ne flags values observers before hsize] at h
    exact absurd h canReturn_io_throw

/-! ### The observer stage of an objective computation -/

/-- The observer stage of one objective computation over input shapes `Γ` and state shapes
`stateShapes`: a successful result of `computed`, a run record over that result's registered
observers (`objective.graph.bufferUpdates`) from `start objective` under `flags`, and the fact
that this run is a possible successful return of the actual observer action on that objective.

As with `ModernClassifierObjective.ObjectiveRecord`, the declaration is indexed by abstract shape
lists and an abstract computation, so it does not mention the classifier's concrete shape lists or
`lossAndDirections`; `ClassifierObserved` is its exact classifier specialization.

Strength: `returned` is the pinned `IO` relation `MonadAttach.CanReturn` of the whole action
`applyObservers flags objective.compiled.context.values objective.graph.bufferUpdates
(start objective)`: from some world token, that Lean definition returns `.ok run`. It unrolls into
per-observer possible returns and in-order applications of their write lists
(`applyObservers_returned`, `ReturnedRun`). It is not evidence of a realized or historical
execution, not uniqueness of the run, not success from every world token or on other inputs,
and not agreement of compiled code with the definitions; and it says nothing about what the
registered callbacks compute beyond their Lean definitions. -/
structure ObservedRecord (Δ : Type) (Γ stateShapes : List Shape)
    (computed : Except ObjectiveFailure (ObjectiveRecord Δ Γ stateShapes)) (flags : Array Bool)
    (start : ObjectiveRecord Δ Γ stateShapes → TorchLean.TensorPack Binary32 stateShapes) where
  /-- The successful objective result. -/
  objective : ObjectiveRecord Δ Γ stateShapes
  /-- It is the result of the objective computation. -/
  success : computed = .ok objective
  /-- A run record over its registered observers from `start objective`; constrained to the
  actual action by `returned`. -/
  run : ObserverRun flags objective.graph.bufferUpdates.toList (start objective)
  /-- `run` is a possible successful return of the actual observer action on this objective's
  registered callbacks, compiled recorded values and starting state. -/
  returned : MonadAttach.CanReturn
    (applyObservers flags objective.compiled.context.values objective.graph.bufferUpdates
      (start objective)) run

/-! ### The classifier -/

section Classifier

variable {Δ : Type}

/-- The classifier state received by the objective's single checked compilation: the state
prefix of `objective.compiled.inputs`, by the library's `TensorPack.split`. -/
def classifierStart {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}
    (objective : ObjectiveResult B hB cfg Δ) :
    TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  (TorchLean.TensorPack.split (ss₁ := ModernShakeClassifier.classifierShapes B hB cfg)
    (ss₂ := [imageShape B, [B, 10]]) objective.compiled.inputs).1

/-- The classifier's registered observers, applied with the recorded values of the objective's
compilation to its starting state, under the actual classifier flags. -/
def classifierObservers {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}
    (objective : ObjectiveResult B hB cfg Δ) :
    IO (ObserverRun (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      objective.observers.toList (classifierStart objective)) :=
  applyObservers (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
    objective.compiled.context.values objective.observers (classifierStart objective)

/-- The observer stage of one classifier batch: `ObservedRecord` at the classifier's inputs
`objectiveInputs B hB cfg` and state shapes `classifierShapes B hB cfg`, with `lossAndDirections`
on exactly these inputs, the actual flags `classifierRequiresGrad` and the starting state
`classifierStart`. Its fields are `objective` (an `ObjectiveResult B hB cfg Δ` after reducible
unfolding), `success : lossAndDirections B hB cfg sel env state images labels = .ok objective`,
`run` over `objective.graph.bufferUpdates` (which is `objective.observers` by definition), and
`returned`, which is definitionally `MonadAttach.CanReturn (classifierObservers objective) run`
(`ClassifierObserved.returned_classifierObservers`): the run is a possible successful return of
the classifier's actual observer action. Field access and structure-instance notation reach
`ObservedRecord` through this reducible abbreviation. `observeClassifier` fills `returned` with
`MonadAttach.attach`. The relation is a logical possible return, not evidence of a realized
execution, and it does not describe the registered callbacks' content. -/
abbrev ClassifierObserved (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10) : Type :=
  ObservedRecord Δ (objectiveInputs B hB cfg) (ModernShakeClassifier.classifierShapes B hB cfg)
    (lossAndDirections B hB cfg sel env state images labels)
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
    (classifierStart (Δ := Δ) (B := B) (hB := hB) (cfg := cfg))

/-- `lossAndDirections`, then, on success, the classifier's observers, run through the pinned
`MonadAttach.attach` so that the returned record carries `returned` for the run it holds. An
objective failure is returned unchanged; an observer failure is thrown with the library's
message. -/
def observeClassifier (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10) :
    IO (Except ObjectiveFailure (ClassifierObserved B hB cfg sel env state images labels)) :=
  match h : lossAndDirections B hB cfg sel env state images labels with
  | .error failure => pure (.error failure)
  | .ok objective =>
      MonadAttach.attach (classifierObservers objective) >>= fun attached =>
        pure (.ok { objective := objective, success := h, run := attached.val,
                    returned := attached.property })

theorem observeClassifier_of_error (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (failure : ObjectiveFailure)
    (failed : lossAndDirections B hB cfg sel env state images labels = .error failure) :
    observeClassifier B hB cfg sel env state images labels = pure (.error failure) := by
  unfold observeClassifier
  split
  next failure' h =>
    have same : failure' = failure := Except.error.inj (h.symm.trans failed)
    subst same
    rfl
  next objective h =>
    have impossible := h.symm.trans failed
    cases impossible

theorem observeClassifier_of_ok (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    observeClassifier B hB cfg sel env state images labels =
      MonadAttach.attach (classifierObservers objective) >>= fun attached =>
        pure (.ok { objective := objective, success := success, run := attached.val,
                    returned := attached.property }) := by
  unfold observeClassifier
  split
  next failure h =>
    have impossible := h.symm.trans success
    cases impossible
  next objective' h =>
    have same : objective' = objective := Except.ok.inj (h.symm.trans success)
    subst same
    rfl

/-- On success, the observers start from exactly the supplied state
(`lossAndDirections_success`, `objectiveInputPack_split`). -/
theorem classifierStart_of_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    classifierStart objective = state := by
  obtain ⟨_, _, _, _, hinputs, _, _, _, _, _⟩ :=
    lossAndDirections_success B hB cfg sel env state images labels objective success
  unfold classifierStart
  rw [hinputs, objectiveInputPack_split]

/-- On success, the recorded values read by the observers are the shape-erased pure evaluation
of the built graph on the supplied inputs (library `compileChecked_context`). -/
theorem classifierRecorded_of_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    objective.compiled.context.values =
      TorchLean.TensorPack.toShapeErasedArray
        (Proofs.Autograd.Algebra.GraphData.eval objective.graph.data
          (objectiveInputPack B hB cfg state images labels) env) := by
  obtain ⟨_, _, _, hchecked, _, _, _, _, _, _⟩ :=
    lossAndDirections_success B hB cfg sel env state images labels objective success
  have hcontext := Runtime.Autograd.TypedGraph.compileChecked_context objective.graph.data _ env
    objective.compiled hchecked
  have hvalues : objective.compiled.context.values =
      TorchLean.TensorPack.toShapeErasedArray objective.compiled.context.toPack :=
    (congrArg Proofs.Autograd.Algebra.TensorContext.values
      (Proofs.Autograd.Algebra.TensorContext.ofPack_toPack objective.compiled.context)).symm
  rw [hvalues, hcontext]

/-- On success, there is one flag per classifier state position (`retainTrainable_ok`). -/
theorem classifierFlags_of_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg).size =
      (ModernShakeClassifier.classifierShapes B hB cfg).length := by
  obtain ⟨_, _, _, _, _, _, _, _, _, masked⟩ :=
    lossAndDirections_success B hB cfg sel env state images labels objective success
  exact (retainTrainable_ok _ objective.reverseDirections objective.directions masked).1

/-- On success, the wrapper's observers are the closures registered by that builder run, its
recorded values are those of the same compilation, its starting state is the supplied state, and
its flag check passes. -/
theorem classifierInputs_of_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    (∃ output : GraphM.Var Shape.scalar,
        objectiveBuild B hB cfg sel = .ok (output, objective.graph)) ∧
      objective.observers = objective.graph.bufferUpdates ∧
      objective.compiled.context.values =
        TorchLean.TensorPack.toShapeErasedArray
          (Proofs.Autograd.Algebra.GraphData.eval objective.graph.data
            (objectiveInputPack B hB cfg state images labels) env) ∧
      classifierStart objective = state ∧
      (ModernShakeClassifier.classifierRequiresGrad B hB cfg).size =
        (ModernShakeClassifier.classifierShapes B hB cfg).length := by
  obtain ⟨output, built, _, _, _, _, _, _, _, _⟩ :=
    lossAndDirections_success B hB cfg sel env state images labels objective success
  exact ⟨⟨output, built⟩, rfl,
    classifierRecorded_of_success B hB cfg sel env state images labels objective success,
    classifierStart_of_success B hB cfg sel env state images labels objective success,
    classifierFlags_of_success B hB cfg sel env state images labels objective success⟩

/-- On success, the wrapper passes its flag check and is the ordered run of the registered
observers. -/
theorem classifierObservers_of_success (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective) :
    classifierObservers objective =
      runObservers (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
        objective.compiled.context.values objective.observers.toList
        (classifierStart objective) :=
  applyObservers_of_size _ _ _ _
    (classifierFlags_of_success B hB cfg sel env state images labels objective success)

/-- After any observer run of a successful objective, every trainable classifier position holds
the supplied state's tensor. -/
theorem classifier_trainable_retained (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (imageShape B)) (labels : Fin B → Fin 10)
    (objective : ObjectiveResult B hB cfg Δ)
    (success : lossAndDirections B hB cfg sel env state images labels = .ok objective)
    (run : ObserverRun (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      objective.observers.toList (classifierStart objective))
    (i : Nat) (hi : i < (ModernShakeClassifier.classifierShapes B hB cfg).length)
    (trainable : (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[i]? = some true) :
    run.after.get ⟨i, hi⟩ = state.get ⟨i, hi⟩ :=
  (run.trainable_get i hi trainable).trans
    (congrArg (fun start => TorchLean.TensorPack.get start ⟨i, hi⟩)
      (classifierStart_of_success B hB cfg sel env state images labels objective success))

/-- Every `ClassifierObserved` record, in particular the one returned by `observeClassifier`, keeps
the supplied state at every trainable position. The proof uses only the record's invariants
(`success` and `run.applied`), not any assumption that the closures were executed. -/
theorem ClassifierObserved.trainable {B : Nat} {hB : 0 < B}
    {cfg : ModernShakeClassifier.ClassifierConfig}
    {sel : ModernShakeClassifier.BlockSelection Binary32 Δ B} {env : Δ}
    {state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)}
    {images : TorchLean.Tensor Binary32 (imageShape B)} {labels : Fin B → Fin 10}
    (observed : ClassifierObserved B hB cfg sel env state images labels) (i : Nat)
    (hi : i < (ModernShakeClassifier.classifierShapes B hB cfg).length)
    (trainable : (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[i]? = some true) :
    observed.run.after.get ⟨i, hi⟩ = state.get ⟨i, hi⟩ :=
  classifier_trainable_retained B hB cfg sel env state images labels observed.objective
    observed.success observed.run i hi trainable

/-- At the classifier, the record's `returned` field is, definitionally, a possible return of the
`classifierObservers` action on the record's objective. -/
theorem ClassifierObserved.returned_classifierObservers {B : Nat} {hB : 0 < B}
    {cfg : ModernShakeClassifier.ClassifierConfig}
    {sel : ModernShakeClassifier.BlockSelection Binary32 Δ B} {env : Δ}
    {state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)}
    {images : TorchLean.Tensor Binary32 (imageShape B)} {labels : Fin B → Fin 10}
    (observed : ClassifierObserved B hB cfg sel env state images labels) :
    MonadAttach.CanReturn
      (classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) observed.objective)
      observed.run :=
  observed.returned

/-- The classifier corollary, from the record alone. The flag count holds. The record's run
unrolls into possible returns of the objective's actual registered callbacks, in registration
order: the `k`-th callback is invoked with `readState` of the state left by the earlier callbacks'
write lists, starting from the supplied `state`, and with `readRecorded` of the recorded forward
values of the same compilation (the shape-erased evaluation of the built graph on the supplied
inputs); each returned list is applied with the existence check, the trainable guard and the shape
check; the result is `run.after`. Every trainable position keeps the supplied tensor
(`ClassifierObserved.trainable`). What the callbacks write at the other positions is whatever
their Lean definitions can return; it is not described here. -/
theorem ClassifierObserved.returned_run {B : Nat} {hB : 0 < B}
    {cfg : ModernShakeClassifier.ClassifierConfig}
    {sel : ModernShakeClassifier.BlockSelection Binary32 Δ B} {env : Δ}
    {state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)}
    {images : TorchLean.Tensor Binary32 (imageShape B)} {labels : Fin B → Fin 10}
    (observed : ClassifierObserved B hB cfg sel env state images labels) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg).size =
        (ModernShakeClassifier.classifierShapes B hB cfg).length ∧
      ReturnedRun (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
        (TorchLean.TensorPack.toShapeErasedArray
          (Proofs.Autograd.Algebra.GraphData.eval observed.objective.graph.data
            (objectiveInputPack B hB cfg state images labels) env))
        observed.objective.graph.bufferUpdates.toList state observed.run.writes
        observed.run.after ∧
      ∀ (i : Nat) (hi : i < (ModernShakeClassifier.classifierShapes B hB cfg).length),
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[i]? = some true →
          observed.run.after.get ⟨i, hi⟩ = state.get ⟨i, hi⟩ := by
  obtain ⟨hsize, hrun⟩ := applyObservers_returned _ _ _ _ observed.run observed.returned
  exact ⟨hsize,
    ReturnedRun.transport
      (classifierRecorded_of_success B hB cfg sel env state images labels observed.objective
        observed.success)
      (classifierStart_of_success B hB cfg sel env state images labels observed.objective
        observed.success)
      hrun,
    fun i hi trainable => observed.trainable i hi trainable⟩

end Classifier

end ModernClassifierObservers
