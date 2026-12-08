import ModernClassifierTrainingSequence
import ModernClassifierObservedOptimizerChecks
import ModernClassifierMeasurement

/-!
# Checks for the training sequence

No classifier objective, observer run or optimizer step of the classifier is built, compiled or
evaluated, and no binary32 arithmetic result is computed.

**The generic helper.** These checks run `runFrom` on a synthetic step over the accepted
two-position fixture of `ModernClassifierObservedOptimizerChecks`: the pre-forward pack
`preForward` (one at the trainable position 0, zero at the buffer position 1), the
library-initialized AdamW states `adamWStates32` (counter zero), the directions `directions32` and
the actual AdamW traversal `updateByFlags adamWStep #[true, false]`. A synthetic batch either
writes a buffer value at position 1 (as an observer write would) and applies that traversal,
recording the buffer tensor held at the start of the batch; or returns an objective failure; or
throws an observer `IO` error.

- `two_batches_check`: from every world token, two batches return the records zero and then one,
  in this order, and the state after the second batch computed from the state the first returned.
- `restart_differs_check`: a second batch restarted from the start state would record zero and
  leave AdamW counter one at the trainable position; the sequence records one (the buffer written
  by the first batch) and leaves counter two. Consumption of the returned tensors and of the
  returned optimizer states is therefore observable.
- `objective_failure_check`: an objective failure of the second batch is returned as
  `.objective` at position one, from the token the first batch left, whatever inputs follow.
- `observer_error_check`: an observer error of the second synthetic batch is thrown unchanged
  with that token, whatever inputs follow; the sequence's result is a thrown error, not a returned
  failure. For the classifier sequences the corresponding exclusion is not a theorem here: it
  follows from the accepted batch results (`classifierBatch_observer_error`,
  `classifierBatch_error_iff`) together with the main module's token-level characterizations.

**The classifier instantiations.** These are covered symbolically: by the main module's
`adamSequence_ok_iff`, `adamSequence_failure_iff`, `adamSequence_throw_iff`,
`adamSequence_shared` and the corresponding AdamW, SGD and SGDW theorems, and here by
`adamW_two_batches_check` (two supplied batches of the actual AdamW sequence: the second actual
`adamWBatch` receives the transport of the first batch's returned tensors and optimizer states,
from the token the first returned) and `adamW_no_batches_check` (no batch: the supplied state is
returned unchanged). `final_testError_check` is only a typing witness: a final state has the
argument types of the existing `ModernClassifierMeasurement.testError`. It is not an established
measurement.
-/

namespace ModernClassifierTrainingSequenceChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (ObjectiveFailure)
open ModernClassifierOptimizer
open ModernClassifierObservedOptimizerChecks
open ModernClassifierTrainingBatch
open ModernClassifierTrainingSequence

/-! ### The generic helper on a synthetic step -/

/-- One synthetic batch: a buffer value written by a successful batch, an objective failure, or
an observer `IO` error. -/
inductive SyntheticBatch where
  /-- A successful batch that writes `value` at the buffer position. -/
  | buffer (value : TorchLean.Tensor Binary32 [1])
  /-- A batch whose objective fails with `failure`. -/
  | objectiveFails (failure : ObjectiveFailure)
  /-- A batch whose observer action throws `error`. -/
  | observerThrows (error : IO.Error)

/-- The carried value: the fixture's two tensors and its two AdamW states. -/
abbrev Carried32 : Type :=
  OptimizerOutput (AdamWFamily Binary32) Binary32 [[1], [1]]

/-- The tensor at the buffer position 1. -/
def bufferOf (tensors : TorchLean.TensorPack Binary32 [[1], [1]]) :
    TorchLean.Tensor Binary32 [1] :=
  tensors.get ⟨1, by decide⟩

/-- The tensors with `value` written at the buffer position 1. -/
def withBuffer (tensors : TorchLean.TensorPack Binary32 [[1], [1]])
    (value : TorchLean.Tensor Binary32 [1]) : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons (tensors.get ⟨0, by decide⟩) (.cons value .nil)

/-- The actual AdamW traversal of the fixture (flags `#[true, false]`, directions one) on the
carried optimizer states and on the carried tensors with `value` written at the buffer
position. -/
def adamW32Step (carried : Carried32) (value : TorchLean.Tensor Binary32 [1]) : Carried32 :=
  updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0
    (withBuffer carried.tensors value) directions32 carried.optimizerStates

/-- The synthetic step. A buffer value records the buffer tensor held at the start of the batch
and carries the AdamW output; an objective failure is returned as `.objective`; an observer error
is thrown. -/
def syntheticStep (carried : Carried32) :
    SyntheticBatch → IO (Except BatchFailure (TorchLean.Tensor Binary32 [1] × Carried32))
  | .buffer value => pure (.ok (bufferOf carried.tensors, adamW32Step carried value))
  | .objectiveFails failure => pure (.error (.objective failure))
  | .observerThrows error => throw error

/-- The start: `preForward` and the library-initialized AdamW states `adamWStates32`. -/
def start32 : Carried32 :=
  { tensors := preForward, optimizerStates := adamWStates32 }

/-- The state after the first batch, which writes one at the buffer position. -/
def first32 : Carried32 :=
  adamW32Step start32 one32

/-- The state after the second batch, which writes zero at the buffer position, computed from the
state after the first batch. -/
def second32 : Carried32 :=
  adamW32Step first32 zero32

/-- A batch started from `start32` records the buffer zero. -/
theorem start32_buffer : bufferOf start32.tensors = zero32 :=
  rfl

/-- After the first batch, the buffer position holds the written one: the AdamW traversal keeps
the frozen position (`updateByFlags_frozen`). -/
theorem first32_buffer : bufferOf first32.tensors = one32 :=
  (updateByFlags_frozen (State := AdamWFamily Binary32) adamWStep #[true, false] 0
    (withBuffer preForward one32) directions32 adamWStates32 1 (by decide) (by decide)).1

/-- One synthetic AdamW traversal advances the counter at the trainable position 0 by one. The
trainable-position equation is `updateByFlags_trainable`; the counter equation then closes
definitionally. The proof does not invoke the library's `Optim.AdamW.update_stepCount`. -/
theorem adamW32Step_counter (carried : Carried32) (value : TorchLean.Tensor Binary32 [1]) :
    (stateAt (adamW32Step carried value).optimizerStates ⟨0, by decide⟩).stepCount =
      (stateAt carried.optimizerStates ⟨0, by decide⟩).stepCount + 1 := by
  first
    | exact congrArg (fun state : Optim.AdamW.State Binary32 [1] => state.stepCount)
        (updateByFlags_trainable (State := AdamWFamily Binary32) adamWStep #[true, false] 0
          (withBuffer carried.tensors value) directions32 carried.optimizerStates 0 (by decide)
          (by decide)).2
    | (unfold adamW32Step
       rw [(updateByFlags_trainable (State := AdamWFamily Binary32) adamWStep #[true, false] 0
         (withBuffer carried.tensors value) directions32 carried.optimizerStates 0 (by decide)
         (by decide)).2]
       rfl)

/-- **Two batches in order.** From every world token, the helper returns the record zero (the
start's buffer) and then the record one (the buffer written by the first batch), and the state
after the second batch, which is computed from the state the first batch returned. -/
theorem two_batches_check (s : Void IO.RealWorld) :
    runFrom syntheticStep 0 start32 [.buffer one32, .buffer zero32] s =
      EST.Out.ok (.ok ([zero32, one32], second32)) s := by
  have firstStep : syntheticStep start32 (.buffer one32) s =
      EST.Out.ok (.ok (zero32, first32)) s := rfl
  have secondStep : syntheticStep first32 (.buffer zero32) s =
      EST.Out.ok (.ok (bufferOf first32.tensors, second32)) s := rfl
  rw [first32_buffer] at secondStep
  exact runFrom_of_trace syntheticStep
    (SequenceTrace.cons firstStep (SequenceTrace.cons secondStep (SequenceTrace.nil second32 s)))
    0

/-- **Consuming differs from restarting.** A second batch restarted from `start32` would record
zero and leave counter one at the trainable position. The sequence's second batch records one and
leaves counter two, and one differs from zero. -/
theorem restart_differs_check :
    bufferOf start32.tensors = zero32 ∧ bufferOf first32.tensors = one32 ∧ one32 ≠ zero32 ∧
      (stateAt (adamW32Step start32 zero32).optimizerStates ⟨0, by decide⟩).stepCount = 1 ∧
      (stateAt second32.optimizerStates ⟨0, by decide⟩).stepCount = 2 :=
  ⟨start32_buffer, first32_buffer, one32_ne_zero32, adamW32Step_counter start32 zero32,
    (adamW32Step_counter first32 zero32).trans
      (congrArg (fun k : Nat => k + 1) (adamW32Step_counter start32 one32))⟩

/-- **A returned failure stops the sequence.** An objective failure of the second batch is
returned as `.objective` at position one, with the token the first batch left, whatever inputs
follow. -/
theorem objective_failure_check (failure : ObjectiveFailure) (remaining : List SyntheticBatch)
    (s : Void IO.RealWorld) :
    runFrom syntheticStep 0 start32 (.buffer one32 :: .objectiveFails failure :: remaining) s =
      EST.Out.ok (.error { index := 1, failure := .objective failure }) s := by
  have firstStep : syntheticStep start32 (.buffer one32) s =
      EST.Out.ok (.ok (zero32, first32)) s := rfl
  have failed : syntheticStep first32 (.objectiveFails failure) s =
      EST.Out.ok (.error (.objective failure)) s := rfl
  exact runFrom_of_trace_failure syntheticStep
    (SequenceTrace.cons firstStep (SequenceTrace.nil first32 s)) (.objectiveFails failure)
    remaining s (.objective failure) failed 0

/-- **A thrown error stops the sequence unchanged.** An observer error of the second synthetic
batch is thrown by the sequence with the same error and token, whatever inputs follow: the result
is a thrown error, not a returned objective or optimizer failure. -/
theorem observer_error_check (error : IO.Error) (remaining : List SyntheticBatch)
    (s : Void IO.RealWorld) :
    runFrom syntheticStep 0 start32 (.buffer one32 :: .observerThrows error :: remaining) s =
      EST.Out.error error s := by
  have firstStep : syntheticStep start32 (.buffer one32) s =
      EST.Out.ok (.ok (zero32, first32)) s := rfl
  have thrown : syntheticStep first32 (.observerThrows error) s = EST.Out.error error s := rfl
  exact runFrom_of_trace_throw syntheticStep
    (SequenceTrace.cons firstStep (SequenceTrace.nil first32 s)) (.observerThrows error)
    remaining s error thrown 0

/-! ### The classifier instantiation, symbolically -/

/-- **Two batches of the actual AdamW sequence.** Every successful return on two supplied batches
runs, from the world token `s`, the actual `adamWBatch` on the first batch with the start state
transported to its size; then, from the token that call returned, the actual `adamWBatch` on the
second batch with the first batch's returned tensors and optimizer states transported to the
second size. The records are the two sizes and losses in order, and the final state is the
second batch's returned state. -/
theorem adamW_two_batches_check {Δ : Type} (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (first second : BatchInput Δ)
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32))
    (returned :
      adamWSequence cfg start [first, second] s = EST.Out.ok (.ok (records, final)) s') :
    ∃ (batch₁ : BatchResult
        (adamWOptimize cfg first (suppliedTensors start first) (suppliedStates start first)))
      (s₁ : Void IO.RealWorld)
      (batch₂ : BatchResult (adamWOptimize cfg second
        (ModernClassifierStateTransport.transport second.size second.positive batch₁.tensors)
        (ModernClassifierOptimizerTransport.transportStates second.size second.positive
          batch₁.optimizerStates))),
      adamWBatch first.size first.positive cfg first.sel first.env
          (ModernClassifierStateTransport.transport first.size first.positive start.tensors)
          first.images first.labels
          (ModernClassifierOptimizerTransport.transportStates first.size first.positive
            start.optimizerStates) s =
        EST.Out.ok (.ok batch₁) s₁ ∧
      adamWBatch second.size second.positive cfg second.sel second.env
          (ModernClassifierStateTransport.transport second.size second.positive batch₁.tensors)
          second.images second.labels
          (ModernClassifierOptimizerTransport.transportStates second.size second.positive
            batch₁.optimizerStates) s₁ =
        EST.Out.ok (.ok batch₂) s' ∧
      records = [{ size := first.size, loss := batch₁.loss },
        { size := second.size, loss := batch₂.loss }] ∧
      final =
        { size := second.size, positive := second.positive, tensors := batch₂.tensors,
          optimizerStates := batch₂.optimizerStates } := by
  have chronology := (adamWSequence_ok_iff cfg start [first, second] s s' records final).1 returned
  cases chronology with
  | cons batch₁ firstStep rest =>
      cases rest with
      | cons batch₂ secondStep last =>
          cases last with
          | nil => exact ⟨batch₁, _, batch₂, firstStep, secondStep, rfl, rfl⟩

/-- **No batch.** The actual AdamW sequence on no batches returns the supplied state itself:
nothing is initialized or reset. -/
theorem adamW_no_batches_check {Δ : Type} (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) :
    adamWSequence (Δ := Δ) cfg start [] = pure (.ok ([], start)) := by
  first
    | rfl
    | exact runFrom_nil _ _ _

/-- **A typing witness only.** Every final state has the argument types of the existing test-error
measurement: its positive size and the tensors at that size can be passed as the checkpoint. No
measurement is evaluated or established. -/
theorem final_testError_check {τ : Spec.Shape} (cfg : ModernShakeClassifier.ClassifierConfig)
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (final : TrainingState cfg State) (name : String) (batchSize : Nat)
    (stream : TorchLean.Data.SampleStream (ModernClassifierMeasurement.ImageSample τ))
    (evaluation : AdamW.EvaluationSet stream.size 10) :
    ∃ value, ModernClassifierMeasurement.testError name batchSize stream evaluation cfg
      final.size final.positive final.tensors = value :=
  ⟨_, rfl⟩

end ModernClassifierTrainingSequenceChecks
