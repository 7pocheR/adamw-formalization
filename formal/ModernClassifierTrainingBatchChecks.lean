import ModernClassifierTrainingBatch
import ModernClassifierObservedOptimizerChecks

/-!
Checks for `ModernClassifierTrainingBatch` on the mixed trainable/frozen binary32 fixture of
`ModernClassifierObservedOptimizerChecks`.

**Conditional domain.** No concrete classifier objective is built, compiled or evaluated here.
The classifier statements of the main module are theorems under their stated hypotheses: an
objective failure `lossAndDirections … = .error failure`; a successful objective together with a
thrown observer action; or a possible return of the batch. These checks run the generic helper
`composeBatch` that every classifier batch instantiates (`classifierBatch` is
`composeBatch (observeClassifier …)`), on fixture phases of the same shape:

- `observe32 computed flags`: the objective outcome `computed` first; only on success, the actual
  observer application `applyObservers` to the fixture's pre-forward state (one at the trainable
  position 0, zero at the buffer position 1), its recorded values and `bufferObserver`;
- `adamW32 optimizerFlags flags`: the actual `applyAdamW` on the returned run's `after`, with the
  fixture's directions and AdamW states.

**Checks.**
- Failure propagation and phase order: an objective failure is returned as `.objective`, unchanged,
  although the observer and optimizer flag counts would both be rejected
  (`objective_failure_check`). An observer failure (one flag for two positions) is thrown with the
  library's message, although the optimizer would also reject its flag count
  (`observer_failure_check`). An optimizer failure after successful observers is returned as
  `.optimizer`, distinct from an objective failure (`optimizer_failure_check`).
- Returned state: the successful batch holds the run `bufferRun` returned by the actual observer
  action and the optimizer output on exactly that run (`success_check`). Every possible successful
  return keeps the observer's returned one at the buffer position, not the pre-forward zero, and
  updates the trainable position at the unchanged pre-forward one (`returned_state_check`, which
  reuses `fixture_frozen_check` and `fixture_trainable_check`).

**Not performed.** No classifier objective or observer run, no BatchNorm content, no numeric
binary32 value of an AdamW step, and no exact-real statement.
-/

namespace ModernClassifierTrainingBatchChecks

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (ObjectiveFailure)
open ModernClassifierObservers
open ModernClassifierOptimizer
open ModernClassifierObservedOptimizer
open ModernClassifierObservedOptimizerChecks
open ModernClassifierTrainingBatch

/-! ### The fixture phases -/

/-- The observe phase of the fixture, in the shape of `observeClassifier`: the objective outcome
first; only on success, the actual observer application to the fixture's pre-forward state and
recorded values. -/
def observe32 (computed : Except ObjectiveFailure Unit) (flags : Array Bool) :
    IO (Except ObjectiveFailure (ObserverRun flags [bufferObserver] preForward)) :=
  match computed with
  | .error failure => pure (.error failure)
  | .ok _ =>
      applyObservers flags recorded32 #[bufferObserver] preForward >>= fun run =>
        pure (.ok run)

/-- The optimizer phase of the fixture: the actual AdamW application to the run's returned state,
with the fixture's directions and AdamW states. -/
def adamW32 (optimizerFlags flags : Array Bool)
    (run : ObserverRun flags [bufferObserver] preForward) :
    Except String (OptimizerOutput (AdamWFamily Binary32) Binary32 [[1], [1]]) :=
  applyAdamW optimizerFlags run.after directions32 adamWStates32

/-- The fixture batch: the generic helper of every classifier batch, on the two fixture phases. -/
def batch32 (computed : Except ObjectiveFailure Unit) (flags optimizerFlags : Array Bool) :
    IO (Except BatchFailure (BatchResult (adamW32 optimizerFlags flags))) :=
  composeBatch (observe32 computed flags) (adamW32 optimizerFlags flags)

/-! ### Failure propagation and phase order -/

/-- An objective failure is returned as `.objective`, unchanged. Neither the observers (their
single flag would be rejected) nor the optimizer (its single flag would be rejected) is
reached. -/
theorem objective_failure_check :
    batch32 (.error (.builder "fixture")) #[true] #[true] =
      (pure (.error (.objective (.builder "fixture"))) :
        IO (Except BatchFailure (BatchResult (adamW32 #[true] #[true])))) := by
  rfl

/-- An observer failure is thrown unchanged: with one flag for two positions, the actual observer
application throws the library's flag-count message, and so does the batch. The optimizer, whose
single flag would also be rejected, is not reached. -/
theorem observer_failure_check :
    batch32 (.ok ()) #[true] #[true] = throw (IO.userError (flagCountMessage 2 1)) := by
  first
    | rfl
    | unfold batch32 composeBatch observe32
      rw [applyObservers_of_size_ne #[true] recorded32 #[bufferObserver] preForward (by decide)]
      rfl

/-- An optimizer failure after successful observers is returned as `.optimizer`, distinct from an
objective failure: the optimizer rejects its single flag for two positions. -/
theorem optimizer_failure_check :
    ∃ message : String, batch32 (.ok ()) #[true, false] #[true] =
      (pure (.error (.optimizer message)) :
        IO (Except BatchFailure (BatchResult (adamW32 #[true] #[true, false])))) :=
  ⟨_, rfl⟩

/-! ### Returned state -/

/-- The successful batch holds the run `bufferRun` returned by the actual observer action
(`buffer_action_check`) and the optimizer's output on exactly that run. -/
theorem success_check :
    batch32 (.ok ()) #[true, false] #[true, false] =
      (pure (.ok
        { observed := bufferRun
          output := updateByFlags (State := AdamWFamily Binary32) adamWStep #[true, false] 0
            bufferRun.after directions32 adamWStates32
          optimized := fixture_adamW_eq }) :
        IO (Except BatchFailure (BatchResult (adamW32 #[true, false] #[true, false])))) := by
  first
    | unfold batch32 composeBatch observe32
      rw [buffer_action_check]
      rfl
    | rfl

/-- Every possible successful return of the fixture batch holds the observer's returned run. Its
output keeps the observer's returned one at the buffer position, not the pre-forward zero, and
updates the trainable position at the unchanged pre-forward one. -/
theorem returned_state_check
    (batch : BatchResult (adamW32 #[true, false] #[true, false]))
    (returned : MonadAttach.CanReturn (batch32 (.ok ()) #[true, false] #[true, false])
      (.ok batch)) :
    batch.observed = bufferRun ∧
      batch.output.tensors.get ⟨1, by decide⟩ = one32 ∧
      preForward.get ⟨1, by decide⟩ = zero32 ∧ one32 ≠ zero32 ∧
      batch.output.tensors.get ⟨0, by decide⟩ =
        (adamWStep (adamWState32 one32) one32 one32).parameters := by
  rw [success_check] at returned
  have hbatch := Except.ok.inj (canReturn_io_pure returned)
  subst hbatch
  exact ⟨rfl, fixture_frozen_check.1, rfl, one32_ne_zero32, fixture_trainable_check.1⟩

end ModernClassifierTrainingBatchChecks
