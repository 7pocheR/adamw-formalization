import ModernClassifierObservers
import ModernShakeClassifierChecks

/-!
Checks for `ModernClassifierObservers`. Every check runs the implemented functions; none
restates a hand-labelled result as a premise.

- **Discrete fixtures.** ℕ-valued tensors of shape `[1]` (TorchLean's array storage) on three
  state positions holding 10, 11, 12, with recorded values 10, 11, 12 (the forward's state
  inputs) and a node value 13. They exercise only the application logic, which performs no
  arithmetic.
  - Pure writes (`applyWrites`): a real write to a position flagged `false`; a write to a
    position flagged `true` skipped, also when its shape is wrong; a missing position; an applied
    shape mismatch with `AnyParam.set`'s message; a failure stopping the list; two write lists at
    disjoint positions (`applyWriteLists`, not order-discriminating); and two writes to the same
    position, within one list and across two lists, where only the stated order gives the result
    (`same_position_order_check`, `same_position_lists_order_check`, `entry_42_ne_43`).
  - Reads: missing state reference, state shape mismatch, missing recorded value, recorded
    shape mismatch, each with the library's message.
  - IO application, evaluated definitionally: a bad flag count; two observers in order, where
    the second reads position 1 of the current state (13, written by the first) and entry 1 of
    the recorded values (still 11), so the result distinguishes current state from fixed forward
    values (`entry_11_ne_13`); an observer write to a position flagged `true` skipped; an
    observer write to a missing position thrown.
  - Possible returns of the actual callbacks (`ReturnedRun`, and the record field relation
    `MonadAttach.CanReturn (applyObservers …) run`). Positive: the callbacks' actual returns,
    one callback and two in order (`copy_returned_check`, `sequential_returned_check`,
    `copy_action_check`, `copy_run_returned_check`). Negative: runs that satisfy every
    write-application invariant of `ObserverRun` but that the callbacks cannot return are
    rejected: the "no update" run, a wrong written value, and a second callback that read the
    stale starting state (`copy_no_update_rejected`, `copy_wrong_value_rejected`,
    `stale_read_rejected`, `no_update_run_rejected_check`, `wrong_value_run_rejected_check`).
- **BatchNorm.** Symbolic IO equalities of the library's own `Layers.batchNorm` update: in
  `.train` it returns scale and bias unchanged, the `updateRunning` running mean and the
  `updateRunning` of the `unbiasedRunningVariance` with sample count `batch * spatial.size`, and
  the momentum, each exactly as the library terms (no arithmetic is evaluated); in `.eval` it
  returns its input. Its flags are `#[true, true, false, false, false]`. Applying a write list of
  that form with those flags, at any carrier, keeps scale and bias even when the returned values
  differ, and writes the running statistics and momentum.
- **Classifier.** With `ModernShakeClassifierChecks.classifier_flags_size`, the wrapper is the
  ordered run of the registered observers for every objective result; the stem normalization
  scale (position 2) is trainable, so after any observer run of a successful objective it holds
  the supplied state's tensor, while the stem running mean (position 4) is not trainable.

**Not performed.** No exact-real or binary32 numeric value of a BatchNorm update, no execution of
the registered closure of the typed-graph hook on a recorded context, no classifier observer
execution, and no bit-level fact. The possible-return checks are logical facts about the Lean
definitions of the fixture callbacks, not evidence of any execution.
-/

namespace ModernClassifierObserversChecks

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObservers

/-! ### Discrete fixtures -/

/-- A one-entry ℕ tensor. -/
def entry (n : Nat) : TorchLean.Tensor Nat [1] :=
  TorchLean.Tensor.full [1] n

/-- Three state positions of shape `[1]` holding 10, 11 and 12. -/
def startState : TorchLean.TensorPack Nat [[1], [1], [1]] :=
  .cons (entry 10) (.cons (entry 11) (.cons (entry 12) .nil))

/-- Recorded values of one forward: the three state inputs as they were at that forward, then one
node value 13. -/
def recordedValues : Array (Spec.SomeTensor Nat) :=
  #[Spec.SomeTensor.ofTensor (entry 10), Spec.SomeTensor.ofTensor (entry 11),
    Spec.SomeTensor.ofTensor (entry 12), Spec.SomeTensor.ofTensor (entry 13)]

/-- The fixture values 11 and 13 are different tensors. -/
theorem entry_11_ne_13 : entry 11 ≠ entry 13 := by
  intro same
  have h0 := congrArg (fun x => TorchLean.Tensor.getScalar x 0) same
  simp [entry] at h0

/-- The fixture values 42 and 43 are different tensors. -/
theorem entry_42_ne_43 : entry 42 ≠ entry 43 := by
  intro same
  have h0 := congrArg (fun x => TorchLean.Tensor.getScalar x 0) same
  simp [entry] at h0

/-- The shape-erased fixture values 11 and 13 are different. -/
theorem ofTensor_entry_11_ne_13 :
    Spec.SomeTensor.ofTensor (entry 11) ≠ Spec.SomeTensor.ofTensor (entry 13) := by
  intro same
  first
    | exact entry_11_ne_13 (eq_of_heq (Spec.SomeTensor.mk.inj same).2)
    | exact entry_11_ne_13 (by
        simpa only [Spec.SomeTensor.ofTensor, Spec.SomeTensor.mk.injEq, heq_eq_eq, true_and]
          using same)

/-! ### Pure writes -/

/-- A write to a position flagged `false` replaces exactly that position. -/
theorem nontrainable_write_check :
    applyWrites #[false, false, false] startState [(1, Spec.SomeTensor.ofTensor (entry 42))] =
      .ok (.cons (entry 10) (.cons (entry 42) (.cons (entry 12) .nil))) := by
  rfl

/-- Writes to a position flagged `true` are skipped, including one of the wrong shape: the trainable
guard precedes the shape check, as in the library trainer. -/
theorem trainable_write_skipped_check :
    applyWrites #[true, false, false] startState
        [(0, Spec.SomeTensor.ofTensor (entry 42)),
          (0, Spec.SomeTensor.ofTensor (TorchLean.Tensor.full [2] (5 : Nat)))] =
      .ok startState := by
  rfl

/-- A write to a missing position fails with the library's message. -/
theorem missing_reference_check :
    applyWrites #[false, false, false] startState [(3, Spec.SomeTensor.ofTensor (entry 42))] =
      .error missingStateMessage := by
  rfl

/-- A write of shape `[2]` to a `[1]` position flagged `false` fails with `AnyParam.set`'s
message. -/
theorem applied_shape_mismatch_check :
    applyWrites #[false, false, false] startState
        [(2, Spec.SomeTensor.ofTensor (TorchLean.Tensor.full [2] (5 : Nat)))] =
      .error (writeShapeMessage [1] [2]) := by
  rfl

/-- A failure stops the list; the earlier successful write is not returned. -/
theorem failure_stops_check :
    applyWrites #[false, false, false] startState
        [(1, Spec.SomeTensor.ofTensor (entry 42)), (3, Spec.SomeTensor.ofTensor (entry 43))] =
      .error missingStateMessage := by
  rfl

/-- Two write lists, each applied at the positions it names. The positions are disjoint, so this
check does not distinguish the order of the lists; `same_position_lists_order_check` does. -/
theorem write_lists_order_check :
    applyWriteLists #[false, false, false] startState
        [#[(1, Spec.SomeTensor.ofTensor (entry 13))],
          #[(2, Spec.SomeTensor.ofTensor (entry 13)), (0, Spec.SomeTensor.ofTensor (entry 11))]] =
      .ok (.cons (entry 11) (.cons (entry 13) (.cons (entry 13) .nil))) := by
  rfl

/-- Two writes to the same position flagged `false` in one list: the later write is the one kept,
and the reverse order keeps the other value (`entry_42_ne_43`). -/
theorem same_position_order_check :
    applyWrites #[false, false, false] startState
        [(1, Spec.SomeTensor.ofTensor (entry 42)), (1, Spec.SomeTensor.ofTensor (entry 43))] =
      .ok (.cons (entry 10) (.cons (entry 43) (.cons (entry 12) .nil))) ∧
    applyWrites #[false, false, false] startState
        [(1, Spec.SomeTensor.ofTensor (entry 43)), (1, Spec.SomeTensor.ofTensor (entry 42))] =
      .ok (.cons (entry 10) (.cons (entry 42) (.cons (entry 12) .nil))) :=
  ⟨by rfl, by rfl⟩

/-- The same position written by two observers' lists: the second list applies to the result of
the first, and the reverse order keeps the other value (`entry_42_ne_43`). -/
theorem same_position_lists_order_check :
    applyWriteLists #[false, false, false] startState
        [#[(1, Spec.SomeTensor.ofTensor (entry 42))], #[(1, Spec.SomeTensor.ofTensor (entry 43))]] =
      .ok (.cons (entry 10) (.cons (entry 43) (.cons (entry 12) .nil))) ∧
    applyWriteLists #[false, false, false] startState
        [#[(1, Spec.SomeTensor.ofTensor (entry 43))], #[(1, Spec.SomeTensor.ofTensor (entry 42))]] =
      .ok (.cons (entry 10) (.cons (entry 42) (.cons (entry 12) .nil))) :=
  ⟨by rfl, by rfl⟩

/-! ### Reads -/

theorem read_missing_state_check :
    readState startState (s := [1]) 3 = throw (IO.userError missingStateMessage) := by
  rfl

theorem read_state_shape_check :
    readState startState (s := [2]) 0 = throw (IO.userError stateShapeMessage) := by
  rfl

theorem read_missing_recorded_check :
    readRecorded recordedValues (s := [1]) 4 = throw (IO.userError missingRecordedMessage) := by
  rfl

theorem read_recorded_shape_check :
    readRecorded recordedValues (s := [2]) 3 = throw (IO.userError recordedShapeMessage) := by
  rfl

/-! ### Observers of the library's closure type -/

/-- Writes the recorded node value (entry 3) to position 1. -/
def copyNodeObserver : GraphM.BufferUpdate Nat := fun _getState getValue => do
  let node : TorchLean.Tensor Nat [1] ← getValue 3
  pure #[(1, Spec.SomeTensor.ofTensor node)]

/-- Reads position 1 of the current state and entry 1 of the recorded values, then writes the
first to position 2 and the second to position 0. -/
def currentAndRecordedObserver : GraphM.BufferUpdate Nat := fun getState getValue => do
  let current : TorchLean.Tensor Nat [1] ← getState 1
  let atForward : TorchLean.Tensor Nat [1] ← getValue 1
  pure #[(2, Spec.SomeTensor.ofTensor current), (0, Spec.SomeTensor.ofTensor atForward)]

/-- Requests a write to a missing position. -/
def missingWriteObserver : GraphM.BufferUpdate Nat := fun _getState _getValue =>
  pure #[(5, Spec.SomeTensor.ofTensor (entry 1))]

/-- Two flags for three positions are rejected with the library's message before any observer
runs. -/
theorem flag_count_check :
    applyObservers #[false, false] recordedValues #[copyNodeObserver] startState =
      throw (IO.userError (flagCountMessage 3 2)) := by
  first
    | exact applyObservers_of_size_ne #[false, false] recordedValues #[copyNodeObserver]
        startState (by decide)
    | rfl

/-- Two observers in order. The second sees position 1 as 13, written by the first, and entry 1
of the recorded values as the forward's 11. Position 2 therefore becomes 13, not the starting 11,
and position 0 becomes 11, not the current 13 (`entry_11_ne_13`). -/
theorem sequential_check :
    ObserverRun.after <$>
        runObservers #[false, false, false] recordedValues
          [copyNodeObserver, currentAndRecordedObserver] startState =
      (pure (.cons (entry 11) (.cons (entry 13) (.cons (entry 13) .nil))) :
        IO (TorchLean.TensorPack Nat [[1], [1], [1]])) := by
  rfl

/-- An observer's write to a position flagged `true` is skipped. -/
theorem observer_trainable_skip_check :
    ObserverRun.after <$>
        runObservers #[false, true, false] recordedValues [copyNodeObserver] startState =
      (pure startState : IO (TorchLean.TensorPack Nat [[1], [1], [1]])) := by
  rfl

/-- An observer's write to a missing position is thrown with the library's message. -/
theorem observer_missing_write_check :
    ObserverRun.after <$>
        runObservers #[false, false, false] recordedValues [missingWriteObserver] startState =
      (throw (IO.userError missingStateMessage) :
        IO (TorchLean.TensorPack Nat [[1], [1], [1]])) := by
  rfl

/-! ### Possible returns of actual callbacks

The relation added to the observer record (`ObservedRecord.returned`) and its unrolling
(`ReturnedRun`) are checked against the actual simple callbacks above. Each negative case is a run
that satisfies every write-application invariant of `ObserverRun` but that the callback cannot
return. -/

/-- `startState` after `copyNodeObserver`'s write: position 1 holds the node value 13. -/
def afterCopy : TorchLean.TensorPack Nat [[1], [1], [1]] :=
  .cons (entry 10) (.cons (entry 13) (.cons (entry 12) .nil))

/-- The actual callback, invoked on `startState` and the recorded values, is `pure` of one write
of the node value 13 to position 1. -/
theorem copy_action_eq :
    copyNodeObserver (readState startState) (readRecorded recordedValues) =
      pure #[(1, Spec.SomeTensor.ofTensor (entry 13))] := by
  rfl

/-- The second callback, invoked on `afterCopy` and the recorded values, writes the current 13 to
position 2 and the recorded 11 to position 0. -/
theorem current_action_eq :
    currentAndRecordedObserver (readState afterCopy) (readRecorded recordedValues) =
      pure #[(2, Spec.SomeTensor.ofTensor (entry 13)),
        (0, Spec.SomeTensor.ofTensor (entry 11))] := by
  rfl

/-- Positive: the callback's actual return, applied. -/
theorem copy_returned_check :
    ReturnedRun #[false, false, false] recordedValues [copyNodeObserver] startState
      [#[(1, Spec.SomeTensor.ofTensor (entry 13))]] afterCopy :=
  .cons (next := afterCopy) (by rw [copy_action_eq]; exact canReturn_io_pure_self _) (by rfl)
    (.nil _)

/-- Negative: a return in which the callback wrote nothing (the "no update" run) is rejected. -/
theorem copy_no_update_rejected :
    ¬ ReturnedRun #[false, false, false] recordedValues [copyNodeObserver] startState [#[]]
      startState := by
  intro h
  obtain ⟨hreturn, _⟩ := ReturnedRun.cons_inv h
  rw [copy_action_eq] at hreturn
  exact absurd (congrArg Array.size (canReturn_io_pure hreturn)) (by decide)

/-- Negative: a return in which the callback wrote 11 instead of the recorded node value 13 is
rejected, although applying that list succeeds. -/
theorem copy_wrong_value_rejected :
    ¬ ReturnedRun #[false, false, false] recordedValues [copyNodeObserver] startState
      [#[(1, Spec.SomeTensor.ofTensor (entry 11))]]
      (.cons (entry 10) (.cons (entry 11) (.cons (entry 12) .nil))) := by
  intro h
  obtain ⟨hreturn, _⟩ := ReturnedRun.cons_inv h
  rw [copy_action_eq] at hreturn
  have hwrites := canReturn_io_pure hreturn
  have hlist : [(1, Spec.SomeTensor.ofTensor (entry 11))] =
      [(1, Spec.SomeTensor.ofTensor (entry 13))] :=
    congrArg Array.toList hwrites
  exact ofTensor_entry_11_ne_13 (Prod.mk.inj (List.cons.inj hlist).1).2

/-- Positive, two callbacks in order: the second is invoked on the state left by the first. -/
theorem sequential_returned_check :
    ReturnedRun #[false, false, false] recordedValues
      [copyNodeObserver, currentAndRecordedObserver] startState
      [#[(1, Spec.SomeTensor.ofTensor (entry 13))],
        #[(2, Spec.SomeTensor.ofTensor (entry 13)), (0, Spec.SomeTensor.ofTensor (entry 11))]]
      (.cons (entry 11) (.cons (entry 13) (.cons (entry 13) .nil))) :=
  .cons (next := afterCopy) (by rw [copy_action_eq]; exact canReturn_io_pure_self _) (by rfl)
    (.cons (next := .cons (entry 11) (.cons (entry 13) (.cons (entry 13) .nil)))
      (by rw [current_action_eq]; exact canReturn_io_pure_self _) (by rfl) (.nil _))

/-- Negative, two callbacks: a return in which the second callback wrote the starting state's 11
at position 2 (as if it had read the state before the first callback) is rejected. -/
theorem stale_read_rejected :
    ¬ ReturnedRun #[false, false, false] recordedValues
      [copyNodeObserver, currentAndRecordedObserver] startState
      [#[(1, Spec.SomeTensor.ofTensor (entry 13))],
        #[(2, Spec.SomeTensor.ofTensor (entry 11)), (0, Spec.SomeTensor.ofTensor (entry 11))]]
      (.cons (entry 11) (.cons (entry 13) (.cons (entry 11) .nil))) := by
  intro h
  obtain ⟨_, next, happlied, hrest⟩ := ReturnedRun.cons_inv h
  have hcopy : applyWrites #[false, false, false] startState
      (#[(1, Spec.SomeTensor.ofTensor (entry 13))] : Array (Nat × Spec.SomeTensor Nat)).toList =
        .ok afterCopy := by
    rfl
  have hnext : next = afterCopy := Except.ok.inj (happlied.symm.trans hcopy)
  subst hnext
  obtain ⟨hreturn, _⟩ := ReturnedRun.cons_inv hrest
  rw [current_action_eq] at hreturn
  have hwrites := canReturn_io_pure hreturn
  have hlist :
      [(2, Spec.SomeTensor.ofTensor (entry 11)), (0, Spec.SomeTensor.ofTensor (entry 11))] =
        [(2, Spec.SomeTensor.ofTensor (entry 13)), (0, Spec.SomeTensor.ofTensor (entry 11))] :=
    congrArg Array.toList hwrites
  exact ofTensor_entry_11_ne_13 (Prod.mk.inj (List.cons.inj hlist).1).2

/-- The run record of the callback's actual return. -/
def copyRun : ObserverRun #[false, false, false] [copyNodeObserver] startState :=
  ObserverRun.cons (observer := copyNodeObserver)
    { writes := #[(1, Spec.SomeTensor.ofTensor (entry 13))], next := afterCopy, applied := rfl }
    (ObserverRun.done _ afterCopy)

/-- A run record satisfying every write-application invariant in which the callback wrote
nothing (review F1's "no update" run). -/
def noUpdateRun : ObserverRun #[false, false, false] [copyNodeObserver] startState :=
  ObserverRun.cons (observer := copyNodeObserver)
    { writes := #[], next := startState, applied := rfl }
    (ObserverRun.done _ startState)

/-- A run record satisfying every write-application invariant in which the callback wrote 11
instead of the recorded node value 13. -/
def wrongValueRun : ObserverRun #[false, false, false] [copyNodeObserver] startState :=
  ObserverRun.cons (observer := copyNodeObserver)
    { writes := #[(1, Spec.SomeTensor.ofTensor (entry 11))]
      next := .cons (entry 10) (.cons (entry 11) (.cons (entry 12) .nil))
      applied := rfl }
    (ObserverRun.done _ _)

/-- The whole action returns `copyRun` (definitional evaluation). -/
theorem copy_action_check :
    applyObservers #[false, false, false] recordedValues #[copyNodeObserver] startState =
      pure copyRun := by
  rfl

/-- Positive, at the record's field: `copyRun` is a possible return of the whole action. -/
theorem copy_run_returned_check :
    MonadAttach.CanReturn
      (applyObservers #[false, false, false] recordedValues #[copyNodeObserver] startState)
      copyRun := by
  rw [copy_action_check]
  exact canReturn_io_pure_self copyRun

/-- Negative, at the record's field: the "no update" run is not a possible return of the whole
action. -/
theorem no_update_run_rejected_check :
    ¬ MonadAttach.CanReturn
      (applyObservers #[false, false, false] recordedValues #[copyNodeObserver] startState)
      noUpdateRun := by
  intro h
  exact copy_no_update_rejected
    (applyObservers_returned #[false, false, false] recordedValues #[copyNodeObserver] startState
      noUpdateRun h).2

/-- Negative, at the record's field: the wrong-value run is not a possible return of the whole
action. -/
theorem wrong_value_run_rejected_check :
    ¬ MonadAttach.CanReturn
      (applyObservers #[false, false, false] recordedValues #[copyNodeObserver] startState)
      wrongValueRun := by
  intro h
  exact copy_wrong_value_rejected
    (applyObservers_returned #[false, false, false] recordedValues #[copyNodeObserver] startState
      wrongValueRun h).2

/-! ### The library's BatchNorm update -/

section BatchNorm

variable {α : Type} [TorchLean.Storage α] [Context α]

/-- `.train`: scale and bias unchanged, the library's running-mean and unbiased running-variance
updates, and the momentum, read from the state. -/
theorem batchNorm_train_update (batch channels : Nat) (spatial : Shape)
    (hWellFormed : (Shape.dim batch (Shape.dim channels spatial)).wellFormed)
    (momentum : Float) (eps : Rat)
    (scale bias runningMean runningVariance : TorchLean.Tensor α (Shape.dim channels Shape.scalar))
    (momentumT : TorchLean.Tensor α Shape.scalar)
    (x : TorchLean.Tensor α (Shape.dim batch (Shape.dim channels spatial))) :
    ∃ update,
      (Runtime.Autograd.Model.Layers.batchNorm batch channels spatial hWellFormed momentum
          eps).updateBuffers = some update ∧
      update .train (.cons scale (.cons bias (.cons runningMean (.cons runningVariance
          (.cons momentumT .nil))))) x =
        pure (.cons scale (.cons bias (.cons
          (Runtime.Autograd.Model.Layers.updateRunning runningMean
            (Runtime.Autograd.Model.Layers.batchChannelStats x).1 momentumT)
          (.cons
            (Runtime.Autograd.Model.Layers.updateRunning runningVariance
              (Runtime.Autograd.Model.Layers.unbiasedRunningVariance
                (Runtime.Autograd.Model.Layers.batchChannelStats x).2
                (batch * Shape.size spatial)) momentumT)
            (.cons momentumT .nil))))) :=
  ⟨_, rfl, by rfl⟩

/-- `.eval`: the state is returned unchanged. -/
theorem batchNorm_eval_update (batch channels : Nat) (spatial : Shape)
    (hWellFormed : (Shape.dim batch (Shape.dim channels spatial)).wellFormed)
    (momentum : Float) (eps : Rat)
    (state : TorchLean.TensorPack α
      (Runtime.Autograd.Model.Layers.batchNorm batch channels spatial hWellFormed momentum
        eps).stateShapes)
    (x : TorchLean.Tensor α (Shape.dim batch (Shape.dim channels spatial))) :
    ∃ update,
      (Runtime.Autograd.Model.Layers.batchNorm batch channels spatial hWellFormed momentum
          eps).updateBuffers = some update ∧
      update .eval state x = pure state :=
  ⟨_, rfl, by rfl⟩

end BatchNorm

/-- The library's BatchNorm flags. -/
theorem batchNorm_flags (batch channels : Nat) (spatial : Shape)
    (hWellFormed : (Shape.dim batch (Shape.dim channels spatial)).wellFormed)
    (momentum : Float) (eps : Rat) :
    (Runtime.Autograd.Model.Layers.batchNorm batch channels spatial hWellFormed momentum
      eps).requiresGrad = #[true, true, false, false, false] :=
  rfl

/-- A BatchNorm-form write list (scale, bias, running mean, running variance, momentum, in
reference order) under the BatchNorm flags, on sixteen channels and any carrier: scale and bias
keep their values even when the returned ones differ; the other three are written. -/
theorem batchNorm_guard_check {α : Type} [TorchLean.Storage α]
    (scale bias mean variance scale' bias' mean' variance' : TorchLean.Tensor α [16])
    (momentumT momentumT' : TorchLean.Tensor α []) :
    applyWrites #[true, true, false, false, false]
        (TorchLean.TensorPack.cons scale (.cons bias (.cons mean (.cons variance
          (.cons momentumT .nil)))) : TorchLean.TensorPack α [[16], [16], [16], [16], []])
        [(0, Spec.SomeTensor.ofTensor scale'), (1, Spec.SomeTensor.ofTensor bias'),
          (2, Spec.SomeTensor.ofTensor mean'), (3, Spec.SomeTensor.ofTensor variance'),
          (4, Spec.SomeTensor.ofTensor momentumT')] =
      .ok (.cons scale (.cons bias (.cons mean' (.cons variance' (.cons momentumT' .nil))))) := by
  rfl

/-! ### The classifier -/

/-- The wrapper passes its flag check for every objective result. -/
theorem classifierObservers_count_check (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) {Δ : Type}
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ) :
    classifierObservers objective =
      runObservers (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
        objective.compiled.context.values objective.observers.toList
        (classifierStart objective) :=
  applyObservers_of_size _ _ _ _ (ModernShakeClassifierChecks.classifier_flags_size B hB cfg)

/-- Position 2 lies inside the 372 classifier positions. -/
theorem stem_scale_position (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig) :
    2 < (ModernShakeClassifier.classifierShapes B hB cfg).length := by
  have hlength := ModernShakeClassifierChecks.classifier_length B hB cfg
  omega

/-- Position 2, the stem normalization scale, is trainable. -/
theorem stem_scale_flag (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[2]? = some true := by
  rw [ModernShakeClassifierChecks.classifierRequiresGrad_eq,
    Array.getElem?_append_left (xs := #[true, true, true, true, false, false, false]) (i := 2)
      (by decide)]
  all_goals first | rfl | decide

/-- Position 4, the stem normalization running mean, is not trainable. -/
theorem stem_mean_flag (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig) :
    (ModernShakeClassifier.classifierRequiresGrad B hB cfg)[4]? = some false := by
  rw [ModernShakeClassifierChecks.classifierRequiresGrad_eq,
    Array.getElem?_append_left (xs := #[true, true, true, true, false, false, false]) (i := 4)
      (by decide)]
  all_goals first | rfl | decide

/-- After any observer run of a successful objective, the stem normalization scale holds the
supplied state's tensor. -/
theorem stem_scale_retained_check {Δ : Type} (B : Nat) (hB : 0 < B)
    (cfg : ModernShakeClassifier.ClassifierConfig)
    (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
    (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
    (labels : Fin B → Fin 10) (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (run : ObserverRun (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      objective.observers.toList (classifierStart objective)) :
    run.after.get ⟨2, stem_scale_position B hB cfg⟩ =
      state.get ⟨2, stem_scale_position B hB cfg⟩ :=
  classifier_trainable_retained B hB cfg sel env state images labels objective success run 2
    (stem_scale_position B hB cfg) (stem_scale_flag B hB cfg)

end ModernClassifierObserversChecks
