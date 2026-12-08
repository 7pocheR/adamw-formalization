import ModernClassifierSeededSequence
import ModernClassifierTrainingSequenceChecks

/-!
# Bounded checks for the classifier sequence with designated coefficients

The list/environment checks reduce only record construction, list operations and natural-number
counter arithmetic. Data tensors and label functions stay symbolic. The synthetic success and
failure checks reuse the existing two-position AdamW fixture and its whole-sequence equations;
they check the result adapter, not the full classifier or a mutable random generator.

`adamW_two_batches_check` is a symbolic consequence of a successful whole classifier action.
It exposes both actual batch calls, their specified environments, the transported returned state
and the shared intermediate world token. No classifier objective, generated coefficient value
or binary32 optimizer arithmetic is numerically evaluated. In particular, different counters
are not asserted to yield unequal coefficients.
-/

namespace ModernClassifierSeededSequenceChecks

open Spec TorchLean
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (ObjectiveFailure)
open ModernClassifierOptimizer
open ModernClassifierTrainingBatch
open ModernClassifierTrainingSequence
open ModernClassifierRandomness
open ModernClassifierSeededSequence

/-- The coefficient seed/counter fixture. No classifier initializer seed is specified. -/
def initial : SeedCounter := ⟨13, 7⟩

/-- All three complete prepared inputs, at their own sizes, with counters 7, 31 and 55. -/
theorem first_second_third_check (first second third : DataBatch) :
    prepare initial [first, second, third] =
      [prepareBatch ⟨13, 7⟩ first, prepareBatch ⟨13, 31⟩ second,
        prepareBatch ⟨13, 55⟩ third] := rfl

/-- Read the environments back from the actual prepared inputs. -/
theorem prepared_environments_check (first second third : DataBatch) :
    (prepare initial [first, second, third]).map BatchInput.env =
      [⟨13, 7⟩, ⟨13, 31⟩, ⟨13, 55⟩] := rfl

/-- The pure rule preserves a nonzero offset after the third completed batch. -/
theorem next_counter_check : Nat.iterate advance 3 initial = ⟨13, 79⟩ := rfl

/-- Projection of every data field recovers the ordered input list. Reversing distinct batches
would fail the same check, regardless of their sizes. -/
theorem data_order_check (g : SeedCounter) (first second : DataBatch)
    (different : first ≠ second) :
    (prepare g [first, second]).map batchData = [first, second] ∧
      (prepare g [first, second]).map batchData ≠ [second, first] := by
  refine ⟨prepare_data g _, ?_⟩
  rw [prepare_data]
  intro reversed
  exact different (List.cons.inj reversed).1

/-- One prepared input retains its dependent image and label fields by definition. -/
theorem data_fields_check (g : SeedCounter) (batch : DataBatch) :
    (prepareBatch g batch).size = batch.size ∧
      (prepareBatch g batch).images = batch.images ∧
      (prepareBatch g batch).labels = batch.labels ∧
      (prepareBatch g batch).sel = selection batch.size ∧
      (prepareBatch g batch).env = g := ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem empty_preparation_check (g : SeedCounter) :
    prepare g [] = [] ∧ Nat.iterate advance 0 g = g := ⟨rfl, rfl⟩

/-! Reduced synthetic control flow, reusing the existing fixture. These are not evaluations of
the full classifier. The fixture's numerical optimizer outputs remain symbolic library terms. -/

open ModernClassifierObservedOptimizerChecks (zero32 one32)
open ModernClassifierTrainingSequenceChecks
  (syntheticStep SyntheticBatch start32 second32)

/-- The original two successful records/state survive the adapter, with the two-batch counter. -/
theorem synthetic_success_check (s : Void IO.RealWorld) :
    withNextCounter (Nat.iterate advance 2 initial)
        (runFrom syntheticStep 0 start32 [.buffer one32, .buffer zero32]) s =
      EST.Out.ok (.ok (([zero32, one32], second32), ⟨13, 55⟩)) s :=
  (withNextCounter_ok_iff _ _ _ _ _ _).2
    ⟨ModernClassifierTrainingSequenceChecks.two_batches_check s, rfl⟩

/-- Failure after a successful batch retains index one and the exact objective failure. No
successful state or counter is returned, whatever unrun suffix is supplied. -/
theorem synthetic_failure_check (failure : ObjectiveFailure) (remaining : List SyntheticBatch)
    (s : Void IO.RealWorld) :
    withNextCounter (Nat.iterate advance (2 + remaining.length) initial)
        (runFrom syntheticStep 0 start32
          (.buffer one32 :: .objectiveFails failure :: remaining)) s =
      EST.Out.ok (.error { index := 1, failure := .objective failure }) s :=
  (withNextCounter_failure_iff _ _ _ _ _).2
    (ModernClassifierTrainingSequenceChecks.objective_failure_check failure remaining s)

/-- A thrown error after the first successful batch is still the same thrown error and token. -/
theorem synthetic_throw_check (error : IO.Error) (remaining : List SyntheticBatch)
    (s : Void IO.RealWorld) :
    withNextCounter (Nat.iterate advance (2 + remaining.length) initial)
        (runFrom syntheticStep 0 start32 (.buffer one32 :: .observerThrows error :: remaining)) s =
      EST.Out.error error s :=
  (withNextCounter_throw_iff _ _ _ _ _).2
    (ModernClassifierTrainingSequenceChecks.observer_error_check error remaining s)

/-! Symbolic connection to the actual classifier actions. -/

/-- Whole-action success supplies the two actual AdamW calls, using `g` then `advance g`, with
the first call's returned tensors/states and token supplied to the second. -/
theorem adamW_two_batches_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (first second : DataBatch) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) (next : SeedCounter)
    (returned : ModernClassifierSeededSequence.adamWSequence cfg start g [first, second] s =
      EST.Out.ok (.ok ((records, final), next)) s') :
    ∃ (batch₁ : BatchResult (adamWOptimize cfg (prepareBatch g first)
        (suppliedTensors start (prepareBatch g first))
        (suppliedStates start (prepareBatch g first))))
      (s₁ : Void IO.RealWorld)
      (batch₂ : BatchResult (adamWOptimize cfg (prepareBatch (advance g) second)
        (ModernClassifierStateTransport.transport second.size second.positive batch₁.tensors)
        (ModernClassifierOptimizerTransport.transportStates second.size second.positive
          batch₁.optimizerStates))),
      adamWBatch first.size first.positive cfg (selection first.size) g
          (ModernClassifierStateTransport.transport first.size first.positive start.tensors)
          first.images first.labels
          (ModernClassifierOptimizerTransport.transportStates first.size first.positive
            start.optimizerStates) s = EST.Out.ok (.ok batch₁) s₁ ∧
      adamWBatch second.size second.positive cfg (selection second.size) (advance g)
          (ModernClassifierStateTransport.transport second.size second.positive batch₁.tensors)
          second.images second.labels
          (ModernClassifierOptimizerTransport.transportStates second.size second.positive
            batch₁.optimizerStates) s₁ = EST.Out.ok (.ok batch₂) s' ∧
      records = [{ size := first.size, loss := batch₁.loss },
        { size := second.size, loss := batch₂.loss }] ∧
      final = { size := second.size, positive := second.positive, tensors := batch₂.tensors,
                optimizerStates := batch₂.optimizerStates } ∧ next = advance (advance g) := by
  have raw := (withNextCounter_ok_iff (Nat.iterate advance 2 g)
    (ModernClassifierTrainingSequence.adamWSequence cfg start
      (prepare g [first, second])) s s' (records, final) next).1 returned
  obtain ⟨batch₁, s₁, batch₂, firstAction, secondAction, hrecords, hfinal⟩ :=
    ModernClassifierTrainingSequenceChecks.adamW_two_batches_check cfg start
      (prepareBatch g first) (prepareBatch (advance g) second) s s' records final raw.1
  exact ⟨batch₁, s₁, batch₂, firstAction, secondAction, hrecords, hfinal, raw.2⟩

/-- The concrete AdamW wrapper on no batches leaves both the state and counter unchanged. -/
theorem adamW_empty_check (cfg : ModernShakeClassifier.ClassifierConfig)
    (start : TrainingState cfg (AdamWFamily Binary32)) (g : SeedCounter)
    (s : Void IO.RealWorld) :
    ModernClassifierSeededSequence.adamWSequence cfg start g [] s =
      EST.Out.ok (.ok (([], start), g)) s := rfl

/-- At a stopping position the same prepared list supplies the indexed environment; the prefix
and suffix retain their original data. No next counter is inferred from a failed result. -/
theorem stopping_input_check (g : SeedCounter) (first failing : DataBatch)
    (remaining : List DataBatch) :
    (prepare g (first :: failing :: remaining))[1]? =
      some (prepareBatch (advance g) failing) ∧
    (prepare g (first :: failing :: remaining)).map batchData =
      first :: failing :: remaining := ⟨rfl, prepare_data g _⟩

end ModernClassifierSeededSequenceChecks

#print axioms ModernClassifierSeededSequence.adamSequence_ok_iff
#print axioms ModernClassifierSeededSequence.adamWSequence_ok_iff
#print axioms ModernClassifierSeededSequence.sgdSequence_ok_iff
#print axioms ModernClassifierSeededSequence.sgdwSequence_ok_iff
#print axioms ModernClassifierSeededSequence.adamWSequence_failure_iff
#print axioms ModernClassifierSeededSequence.adamWSequence_throw_iff
#print axioms ModernClassifierSeededSequenceChecks.adamW_two_batches_check
