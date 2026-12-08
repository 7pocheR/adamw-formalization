import ModernClassifierObservedOptimizer
import ModernClassifierObjectiveChecks

/-!
Checks for `ModernClassifierObservedOptimizer` on a mixed trainable/frozen binary32 fixture. Every
check runs the actual observer application (`applyObservers` with a callback of the library's
closure type) and the actual optimizer application (`applyAdamW`, its traversal `updateByFlags`
with the library's `Optim.AdamW.update` through `adamWStep`). No binary32 arithmetic result is
evaluated: AdamW outputs stay as the library terms, and only tensors built from the words
`binary32One` and `binary32Zero` are compared (`ModernClassifierObjectiveChecks.one_ne_zero_check`).

**Fixture.** Two positions of shape `[1]` with flags `#[true, false]`. The pre-forward state holds
one at the trainable position 0 and zero at the buffer position 1. The recorded values are the two
state inputs and one node value (one). The observer requests zero at position 0 and the recorded
node value at position 1.

- The actual observer action returns the run whose state is one at both positions: the trainable
  guard skipped the request at position 0, and position 1 received the node value
  (`buffer_action_check`, `buffer_returned_check`).
- AdamW on that returned state succeeds with the traversal (`fixture_adamW_eq`), and the generic
  composition lemma gives the positional outcome (`fixture_positional`).
- Buffer position 1: the output is the observer's returned one, not the original buffer zero, and
  the AdamW state there is retained (`fixture_frozen_check`). This holds for every possible return
  of the actual action (`fixture_any_return_frozen_check`). Feeding the pre-forward state instead
  would keep zero (`fixture_stale_state_differs`).
- Trainable position 0: the output is AdamW applied to the unchanged pre-forward one, although the
  observer had requested zero there (`fixture_trainable_check`), for every run record
  (`fixture_any_run_trainable_check`).

**Not performed.** No classifier observer or optimizer run, no BatchNorm content, no numeric
binary32 value of an AdamW step, and no exact-real statement.
-/

namespace ModernClassifierObservedOptimizerChecks

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32 binary32Half)
open ModernClassifierObjective (binary32One binary32Zero)
open ModernClassifierObservers
open ModernClassifierOptimizer
open ModernClassifierObservedOptimizer

/-! ### Binary32 values -/

/-- The binary32 tensor `[1]` holding one. -/
def one32 : TorchLean.Tensor Binary32 [1] :=
  TorchLean.Tensor.full [1] binary32One

/-- The binary32 tensor `[1]` holding zero. -/
def zero32 : TorchLean.Tensor Binary32 [1] :=
  TorchLean.Tensor.full [1] binary32Zero

/-- The two fixture tensors differ (`ModernClassifierObjectiveChecks.one_ne_zero_check`). -/
theorem one32_ne_zero32 : one32 ≠ zero32 := by
  intro same
  have h0 := congrArg (fun x => TorchLean.Tensor.getScalar x 0) same
  first
    | (simp only [one32, zero32, TorchLean.Tensor.getScalar_full] at h0;
        exact ModernClassifierObjectiveChecks.one_ne_zero_check h0)
    | (simp [one32, zero32] at h0;
        exact ModernClassifierObjectiveChecks.one_ne_zero_check h0)

/-! ### The observer stage -/

/-- The pre-forward state: one at the trainable position 0, zero at the buffer position 1. -/
def preForward : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons one32 (.cons zero32 .nil)

/-- Recorded values of the forward: the two state inputs, then one node value (one). -/
def recorded32 : Array (Spec.SomeTensor Binary32) :=
  #[Spec.SomeTensor.ofTensor one32, Spec.SomeTensor.ofTensor zero32,
    Spec.SomeTensor.ofTensor one32]

/-- An observer of the library's closure type: it requests zero at the trainable position 0 and
the recorded node value (entry 2) at the buffer position 1. -/
def bufferObserver : GraphM.BufferUpdate Binary32 := fun _getState getValue => do
  let node : TorchLean.Tensor Binary32 [1] ← getValue 2
  pure #[(0, Spec.SomeTensor.ofTensor zero32), (1, Spec.SomeTensor.ofTensor node)]

/-- The state after the observer: position 0 kept by the trainable guard, position 1 the node. -/
def returned32 : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons one32 (.cons one32 .nil)

/-- The run record of the observer's actual return. -/
def bufferRun : ObserverRun #[true, false] [bufferObserver] preForward :=
  ObserverRun.cons (observer := bufferObserver)
    { writes := #[(0, Spec.SomeTensor.ofTensor zero32), (1, Spec.SomeTensor.ofTensor one32)]
      next := returned32
      applied := rfl }
    (ObserverRun.done _ returned32)

/-- The actual observer action returns `bufferRun` (definitional evaluation). -/
theorem buffer_action_check :
    applyObservers #[true, false] recorded32 #[bufferObserver] preForward = pure bufferRun := by
  rfl

/-- `bufferRun` is a possible return of the actual action: the record-field relation. -/
theorem buffer_returned_check :
    MonadAttach.CanReturn (applyObservers #[true, false] recorded32 #[bufferObserver] preForward)
      bufferRun := by
  rw [buffer_action_check]
  exact canReturn_io_pure_self bufferRun

/-! ### The optimizer stage -/

/-- Directions one at both positions. -/
def directions32 : TorchLean.TensorPack Binary32 [[1], [1]] :=
  .cons one32 (.cons one32 .nil)

/-- The library AdamW initializer: rate, decay and betas one-half, epsilon one. -/
def adamWState32 (tensor : TorchLean.Tensor Binary32 [1]) : Optim.AdamW.State Binary32 [1] :=
  Optim.AdamW.init binary32Half binary32Half binary32Half binary32Half binary32One tensor

/-- AdamW states of the two positions. -/
def adamWStates32 : StateList (AdamWFamily Binary32) Binary32 [[1], [1]] :=
  .cons (adamWState32 one32) (.cons (adamWState32 zero32) .nil)

/-- The actual AdamW application to the returned observer state succeeds with the traversal. -/
theorem fixture_adamW_eq :
    applyAdamW #[true, false] bufferRun.after directions32 adamWStates32 =
      .ok (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0
        bufferRun.after directions32 adamWStates32) :=
  applyTrainable_of_size (State := AdamWFamily Binary32) adamWStep #[true, false]
    bufferRun.after directions32 adamWStates32 (by decide)

/-- The generic composition lemma on the actual observer run and the actual AdamW step. -/
theorem fixture_positional :
    PositionalUpdate (State := AdamWFamily Binary32) adamWStep #[true, false] preForward
      bufferRun.after directions32 adamWStates32
      (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 bufferRun.after
        directions32 adamWStates32) :=
  observerRun_positional (State := AdamWFamily Binary32) adamWStep bufferRun directions32
    adamWStates32

/-! ### Discriminating checks -/

/-- Buffer position 1: the AdamW output is the observer's returned one, not the original buffer
zero, and the AdamW state there is retained. -/
theorem fixture_frozen_check :
    (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 bufferRun.after
        directions32 adamWStates32).tensors.get ⟨1, by decide⟩ = one32 ∧
      stateAt (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0
        bufferRun.after directions32 adamWStates32).optimizerStates ⟨1, by decide⟩ =
        adamWState32 zero32 ∧
      preForward.get ⟨1, by decide⟩ = zero32 ∧ one32 ≠ zero32 :=
  ⟨(fixture_positional.frozen 1 (by decide) (by decide)).1,
    (fixture_positional.frozen 1 (by decide) (by decide)).2, rfl, one32_ne_zero32⟩

/-- Trainable position 0: the AdamW output is AdamW applied to the unchanged pre-forward one,
although the observer's write list requested zero there. -/
theorem fixture_trainable_check :
    (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 bufferRun.after
        directions32 adamWStates32).tensors.get ⟨0, by decide⟩ =
        (adamWStep (adamWState32 one32) one32 one32).parameters ∧
      bufferRun.writes =
        [#[(0, Spec.SomeTensor.ofTensor zero32), (1, Spec.SomeTensor.ofTensor one32)]] ∧
      bufferRun.after.get ⟨0, by decide⟩ = preForward.get ⟨0, by decide⟩ ∧
      zero32 ≠ one32 :=
  ⟨(fixture_positional.trainable 0 (by decide) (by decide)).1, rfl, rfl,
    fun same => one32_ne_zero32 same.symm⟩

/-- Every possible return of the actual observer action gives, after AdamW, the observer's
returned value at the buffer position. -/
theorem fixture_any_return_frozen_check
    (run : ObserverRun #[true, false]
      (#[bufferObserver] : Array (GraphM.BufferUpdate Binary32)).toList preForward)
    (returned : MonadAttach.CanReturn
      (applyObservers #[true, false] recorded32 #[bufferObserver] preForward) run) :
    (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 run.after
        directions32 adamWStates32).tensors.get ⟨1, by decide⟩ = one32 := by
  rw [buffer_action_check] at returned
  rw [canReturn_io_pure returned]
  exact (fixture_positional.frozen 1 (by decide) (by decide)).1

/-- For every run record of this observer, AdamW updates the trainable position at the
pre-forward one. -/
theorem fixture_any_run_trainable_check
    (run : ObserverRun #[true, false] [bufferObserver] preForward) :
    (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 run.after
        directions32 adamWStates32).tensors.get ⟨0, by decide⟩ =
      (adamWStep (adamWState32 one32) one32 one32).parameters :=
  ((observerRun_positional (State := AdamWFamily Binary32) adamWStep run directions32
    adamWStates32).trainable 0 (by decide) (by decide)).1

/-- Feeding the pre-forward state to the optimizer instead of the returned observer state keeps
the original buffer value zero at position 1; the composed step keeps the returned one. -/
theorem fixture_stale_state_differs :
    (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 preForward
        directions32 adamWStates32).tensors.get ⟨1, by decide⟩ = zero32 ∧
      (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 bufferRun.after
          directions32 adamWStates32).tensors.get ⟨1, by decide⟩ ≠
        (updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0 preForward
          directions32 adamWStates32).tensors.get ⟨1, by decide⟩ := by
  have stale := (updateByFlags_frozen (State := AdamWFamily Binary32) adamWStep #[true, false] 0
    preForward directions32 adamWStates32 1 (by decide) (by decide)).1
  have composed := (fixture_positional.frozen 1 (by decide) (by decide)).1
  refine ⟨stale, ?_⟩
  rw [composed, stale]
  exact one32_ne_zero32

end ModernClassifierObservedOptimizerChecks
