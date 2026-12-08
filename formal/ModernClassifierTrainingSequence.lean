import ModernClassifierTrainingBatch
import ModernClassifierOptimizerTransport

/-!
# Successive classifier batches through their returned state

The designated experiment's trajectory losses and its final checkpoint must come from successive
calls of the actual batch computation, each on the state returned by the call before it. This
module composes the accepted single-batch `IO` actions of `ModernClassifierTrainingBatch` into a
finite chronological sequence. It discharges the state-flow dependency only: initialization, the
generation of the inputs, the schedule and the complete experimental protocol are not part of it.

**Generic helper.** `runFrom step index carried inputs` runs the `IO` action `step carried input`
for the supplied inputs in order. A step returns `.error failure` or `.ok (record, next)`, and
`next` is the carried value of the following step. The helper:

- after the last input returns `.ok (records, final)`: one record per input, in input order, and
  the carried value left by the last step;
- stops at the first `.error failure` and returns `.error { index, failure }`, with the position
  of the failing input (counted from `index`) and the step's own failure; later inputs are not
  run;
- catches nothing: an `IO` error thrown by a step is thrown by the sequence, with the same
  world-token result.

`SequenceTrace step carried inputs s records final s'` is the chronology at the level of world
tokens: the first step runs from token `s` on `carried`, every later step runs from the token and
on the carried value returned by the step before it, and the last returned token is `s'`. The
three outcomes are characterized by equivalences of world-token equations (`runFrom_ok_iff`,
`runFrom_failure_iff`, `runFrom_throw_iff`). The failure and error forms give the successful
prefix as a trace, followed by the failing step's own equation from the token that prefix left.
No separately quantified possible return of a single step replaces this threading.

**Classifier sequence.** A `BatchInput Δ` is one supplied batch: a positive size, its images and
labels, and the explicitly supplied block selection and environment. A `TrainingState cfg State`
is the carried state: a positive size with the parameter and buffer tensors and the optimizer
states at that size. It is the abbreviation
`SizedState (fun B hB => ModernShakeClassifier.classifierShapes B hB cfg) State`. Like the accepted
`BatchResult`, the structure `SizedState` is declared over an abstract shape family and is
specialized to the exact classifier shape family only afterwards, so that declaring the record
does not elaborate the concrete classifier shape list. The specialization has the same positive
size, the exact index `classifierShapes size positive cfg` (up to beta reduction), the tensors and
the optimizer states. `batchStep optimize action current input`:

1. transports the carried tensors and optimizer states to the batch's size with the accepted
   `ModernClassifierStateTransport.transport` and
   `ModernClassifierOptimizerTransport.transportStates` (`suppliedTensors`, `suppliedStates`).
   When the batch's size index is definitionally the carried one (the positivity proofs may
   differ), both are the identity (`transport_self`, `transportStates_self`); otherwise they are
   the accepted casts along `classifierShapes_batch_eq`;
2. runs the method's batch action on them;
3. on success records the batch's size and `BatchResult.loss`, and carries `BatchResult.tensors`
   and `BatchResult.optimizerStates` at the batch's size (`recordBatch`).

Nothing is initialized, reset, rewritten or recomputed between batches. The four delivered
sequences instantiate the helper with the accepted actions, with the method's coefficients fixed
for the whole sequence:

- `adamSequence cfg lam`: `adamBatch … lam` (`adamAction_eq`);
- `adamWSequence cfg`: `adamWBatch` (`adamWAction_eq`);
- `sgdSequence cfg α lam η`: `sgdBatch … α lam η` (`sgdAction_eq`);
- `sgdwSequence cfg α lam η`: `sgdwBatch … α lam η` (`sgdwAction_eq`).

**Proved here.** `Chronology optimize action start inputs s records final s'` states, for each
batch in order: the actual action's world-token equation on the state returned by the batch
before it (the supplied `start` for the first), transported to this batch's size; the record of
this batch's size and loss; and the carried state built from its returned tensors and optimizer
states. For each method:

- success is exactly a chronology (`adamSequence_ok_iff`, …); there is one record per batch and
  the recorded sizes are those of the inputs, in order (`Chronology.length_eq`,
  `Chronology.sizes`);
- a returned failure at position `k` is exactly a chronology of the first `k` batches followed by
  the action of batch `k` returning that failure, from the token the prefix left
  (`adamSequence_failure_iff`, …);
- a thrown `IO` error is exactly a chronology of a prefix followed by the next batch's action
  throwing the same error with the same world-token result (`adamSequence_throw_iff`, …). That an
  observer error is thrown by the sequence, and not returned as an objective or optimizer
  failure, is a consequence of the accepted batch results (`classifierBatch_observer_error`,
  `classifierBatch_error_iff`) together with these token-level characterizations; it is not a
  separate theorem here;
- the actual updates keep the stored optimizer fields: from shared values and counter `t` at the
  start, the final optimizer states store the same values with counter `t` plus the number of
  batches (Adam, AdamW), or the same rate and momentum (SGD, SGDW), at the actual flags of the
  final size (`adamSequence_shared`, …, from the accepted `applyAdam_shared`, … and
  `adamShared_transportStates`, …).

Each recorded loss is `batch.loss`, that is `batch.observed.objective.loss`, and
`batch.observed.success` is the equation of `lossAndDirections` on that batch's own selection,
environment, images, labels and transported pre-forward state. The accepted `adamBatch_returned`,
… apply to every batch of a chronology, whose action equation gives the possible return. The
final state's `size`, `positive` and `tensors` have the types of the source batch size, its
positivity and the checkpoint of the existing `ModernClassifierMeasurement.testError`; the checks
give only a typing witness of this, not an established measurement.

**Not established.** The inputs, selectors and environments are supplied: no loader order, epoch,
sampling, seeded history or random generator is constructed or assumed. No schedule or rate
change is applied; later protocol composition must supply both. No initialization of tensors or
optimizer states, decoding, scalar backend, callback content or aggregation is defined. No
recorded loss is recomputed at later parameters or read as the empirical risk of a final model,
and no value at one batch size is related to any at another. The world-token equations and
`MonadAttach.CanReturn` describe the Lean definitions; they are not evidence of a realized or
historical execution and state no agreement with native, GPU or PyTorch execution.
-/

namespace ModernClassifierTrainingSequence

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObservers
open ModernClassifierOptimizer
open ModernClassifierObservedOptimizer
open ModernClassifierOptimizerSetup
open ModernClassifierTrainingBatch

/-! ### The generic iteration -/

/-- A failure of a sequence: the position of the failing input, counted from the starting index,
and the failing step's own failure, unchanged. -/
structure SequenceFailure (Failure : Type) where
  /-- Position of the failing input. -/
  index : Nat
  /-- The failing step's own failure. -/
  failure : Failure

section Generic

variable {Carried Input Record Failure : Type}

/-- One step's record placed before the records of the later steps. A failure of the later steps
is kept unchanged. -/
def prependRecord (record : Record) :
    Except (SequenceFailure Failure) (List Record × Carried) →
      Except (SequenceFailure Failure) (List Record × Carried)
  | .error failure => .error failure
  | .ok done => .ok (record :: done.1, done.2)

/-- After the step at position `index`: its failure is returned with that position and nothing
else runs; on success `remaining` runs on the produced carried value, and the produced record is
placed first. -/
def continueAfter (index : Nat)
    (remaining : Carried → IO (Except (SequenceFailure Failure) (List Record × Carried))) :
    Except Failure (Record × Carried) →
      IO (Except (SequenceFailure Failure) (List Record × Carried))
  | .error failure => pure (.error { index := index, failure := failure })
  | .ok produced => remaining produced.2 >>= fun tail => pure (prependRecord produced.1 tail)

/-- **The iteration helper.** The step on the first input and the carried value; on success, the
remaining inputs from the produced carried value, at the next position. Nothing is caught. -/
def runFrom (step : Carried → Input → IO (Except Failure (Record × Carried))) :
    Nat → Carried → List Input → IO (Except (SequenceFailure Failure) (List Record × Carried))
  | _, carried, [] => pure (.ok ([], carried))
  | index, carried, input :: rest =>
      step carried input >>= continueAfter index (fun next => runFrom step (index + 1) next rest)

theorem runFrom_nil (step : Carried → Input → IO (Except Failure (Record × Carried)))
    (index : Nat) (carried : Carried) :
    runFrom step index carried [] = pure (.ok ([], carried)) := by
  first
    | rfl
    | simp only [runFrom]

theorem runFrom_cons (step : Carried → Input → IO (Except Failure (Record × Carried)))
    (index : Nat) (carried : Carried) (input : Input) (rest : List Input) :
    runFrom step index carried (input :: rest) =
      (step carried input >>=
        continueAfter index (fun next => runFrom step (index + 1) next rest)) := by
  first
    | rfl
    | simp only [runFrom]

/-! #### One step at the level of world tokens -/

/-- A step that returns a failure ends the sequence with that failure at its position, with the
step's world-token result. -/
theorem runFrom_cons_failure_world
    (step : Carried → Input → IO (Except Failure (Record × Carried))) (index : Nat)
    (carried : Carried) (input : Input) (rest : List Input) {s s₁ : Void IO.RealWorld}
    {failure : Failure} (hstep : step carried input s = EST.Out.ok (.error failure) s₁) :
    runFrom step index carried (input :: rest) s =
      EST.Out.ok (.error { index := index, failure := failure }) s₁ := by
  rw [runFrom_cons]
  exact io_bind_ok hstep

/-- A step that throws makes the sequence throw the same error, with the same world-token
result. -/
theorem runFrom_cons_throw_world
    (step : Carried → Input → IO (Except Failure (Record × Carried))) (index : Nat)
    (carried : Carried) (input : Input) (rest : List Input) {s s₁ : Void IO.RealWorld}
    {e : IO.Error} (hstep : step carried input s = EST.Out.error e s₁) :
    runFrom step index carried (input :: rest) s = EST.Out.error e s₁ := by
  rw [runFrom_cons]
  exact io_bind_error hstep

/-- After a successful step, the remaining inputs run from the produced carried value and from the
world token the step returned. -/
theorem runFrom_cons_ok_world
    (step : Carried → Input → IO (Except Failure (Record × Carried))) (index : Nat)
    (carried : Carried) (input : Input) (rest : List Input) {s s₁ : Void IO.RealWorld}
    {record : Record} {next : Carried}
    (hstep : step carried input s = EST.Out.ok (.ok (record, next)) s₁) :
    runFrom step index carried (input :: rest) s =
      (runFrom step (index + 1) next rest >>= fun tail => pure (prependRecord record tail)) s₁ := by
  rw [runFrom_cons]
  exact io_bind_ok hstep

theorem runFrom_cons_ok_ok_world
    (step : Carried → Input → IO (Except Failure (Record × Carried))) (index : Nat)
    (carried : Carried) (input : Input) (rest : List Input) {s s₁ s₂ : Void IO.RealWorld}
    {record : Record} {next : Carried}
    {tail : Except (SequenceFailure Failure) (List Record × Carried)}
    (hstep : step carried input s = EST.Out.ok (.ok (record, next)) s₁)
    (htail : runFrom step (index + 1) next rest s₁ = EST.Out.ok tail s₂) :
    runFrom step index carried (input :: rest) s = EST.Out.ok (prependRecord record tail) s₂ := by
  rw [runFrom_cons_ok_world step index carried input rest hstep]
  exact io_bind_ok htail

theorem runFrom_cons_ok_throw_world
    (step : Carried → Input → IO (Except Failure (Record × Carried))) (index : Nat)
    (carried : Carried) (input : Input) (rest : List Input) {s s₁ s₂ : Void IO.RealWorld}
    {record : Record} {next : Carried} {e : IO.Error}
    (hstep : step carried input s = EST.Out.ok (.ok (record, next)) s₁)
    (htail : runFrom step (index + 1) next rest s₁ = EST.Out.error e s₂) :
    runFrom step index carried (input :: rest) s = EST.Out.error e s₂ := by
  rw [runFrom_cons_ok_world step index carried input rest hstep]
  exact io_bind_error htail

/-! #### The chronology of a successful sequence -/

/-- **The world-token chronology.** From world token `s` and carried value `carried`, the steps on
`inputs` return, in order, the records `records`. Each step runs from the world token and on the
carried value returned by the step before it. The last carried value is `final` and the last
returned world token is `s'`. -/
inductive SequenceTrace (step : Carried → Input → IO (Except Failure (Record × Carried))) :
    Carried → List Input → Void IO.RealWorld → List Record → Carried → Void IO.RealWorld → Prop
  /-- No inputs: no records; the carried value and the world token are unchanged. -/
  | nil (carried : Carried) (s : Void IO.RealWorld) : SequenceTrace step carried [] s [] carried s
  /-- The first step returns `.ok (record, next)` from token `s` with token `s₁`; the remaining
  inputs continue from `next` and `s₁`. -/
  | cons {carried : Carried} {input : Input} {rest : List Input} {s s₁ s' : Void IO.RealWorld}
      {record : Record} {next : Carried} {records : List Record} {final : Carried} :
      step carried input s = EST.Out.ok (.ok (record, next)) s₁ →
      SequenceTrace step next rest s₁ records final s' →
      SequenceTrace step carried (input :: rest) s (record :: records) final s'

/-- One record per input. -/
theorem SequenceTrace.length_eq
    {step : Carried → Input → IO (Except Failure (Record × Carried))} {carried : Carried}
    {inputs : List Input} {s : Void IO.RealWorld} {records : List Record} {final : Carried}
    {s' : Void IO.RealWorld} (trace : SequenceTrace step carried inputs s records final s') :
    records.length = inputs.length := by
  induction trace with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun k : Nat => k + 1) ih

theorem runFrom_of_trace (step : Carried → Input → IO (Except Failure (Record × Carried)))
    {carried : Carried} {inputs : List Input} {s : Void IO.RealWorld} {records : List Record}
    {final : Carried} {s' : Void IO.RealWorld}
    (trace : SequenceTrace step carried inputs s records final s') (index : Nat) :
    runFrom step index carried inputs s = EST.Out.ok (.ok (records, final)) s' := by
  induction trace generalizing index with
  | nil carried s =>
      first
        | rfl
        | (rw [runFrom_nil]; rfl)
        | rw [runFrom_nil]
  | cons hstep _ ih =>
      exact runFrom_cons_ok_ok_world step index _ _ _ hstep (ih (index + 1))

theorem trace_of_runFrom (step : Carried → Input → IO (Except Failure (Record × Carried))) :
    ∀ (inputs : List Input) (index : Nat) (carried : Carried) (s s' : Void IO.RealWorld)
      (records : List Record) (final : Carried),
      runFrom step index carried inputs s = EST.Out.ok (.ok (records, final)) s' →
      SequenceTrace step carried inputs s records final s' := by
  intro inputs
  induction inputs with
  | nil =>
      intro index carried s s' records final returned
      rw [runFrom_nil] at returned
      have same : (EST.Out.ok (.ok ([], carried)) s :
          EST.Out IO.Error IO.RealWorld
            (Except (SequenceFailure Failure) (List Record × Carried))) =
          EST.Out.ok (.ok (records, final)) s' := returned
      injection same with hvalue htoken
      have hpair : (([], carried) : List Record × Carried) = (records, final) :=
        Except.ok.inj hvalue
      injection hpair with hrecords hfinal
      subst hrecords
      subst hfinal
      subst htoken
      exact SequenceTrace.nil _ _
  | cons input rest ih =>
      intro index carried s s' records final returned
      obtain ⟨outcome, houtcome⟩ : ∃ outcome, step carried input s = outcome := ⟨_, rfl⟩
      cases outcome with
      | ok result s₁ =>
          cases result with
          | error failure =>
              have same : (EST.Out.ok (.error { index := index, failure := failure }) s₁ :
                  EST.Out IO.Error IO.RealWorld
                    (Except (SequenceFailure Failure) (List Record × Carried))) =
                  EST.Out.ok (.ok (records, final)) s' :=
                (runFrom_cons_failure_world step index carried input rest houtcome).symm.trans
                  returned
              cases same
          | ok produced =>
              obtain ⟨record, next⟩ := produced
              obtain ⟨tailOutcome, htail⟩ :
                  ∃ outcome, runFrom step (index + 1) next rest s₁ = outcome := ⟨_, rfl⟩
              cases tailOutcome with
              | ok tail s₂ =>
                  have same : (EST.Out.ok (prependRecord record tail) s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.ok (.ok (records, final)) s' :=
                    (runFrom_cons_ok_ok_world step index carried input rest houtcome
                      htail).symm.trans returned
                  injection same with hvalue htoken
                  cases tail with
                  | error failure =>
                      have impossible : (Except.error failure :
                          Except (SequenceFailure Failure) (List Record × Carried)) =
                          .ok (records, final) := hvalue
                      cases impossible
                  | ok done =>
                      obtain ⟨doneRecords, doneFinal⟩ := done
                      have hpair : ((record :: doneRecords, doneFinal) : List Record × Carried) =
                          (records, final) := Except.ok.inj hvalue
                      injection hpair with hrecords hfinal
                      subst hrecords
                      subst hfinal
                      subst htoken
                      exact SequenceTrace.cons houtcome (ih (index + 1) next s₁ _ _ _ htail)
              | error e s₂ =>
                  have same : (EST.Out.error e s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.ok (.ok (records, final)) s' :=
                    (runFrom_cons_ok_throw_world step index carried input rest houtcome
                      htail).symm.trans returned
                  cases same
      | error e s₁ =>
          have same : (EST.Out.error e s₁ :
              EST.Out IO.Error IO.RealWorld
                (Except (SequenceFailure Failure) (List Record × Carried))) =
              EST.Out.ok (.ok (records, final)) s' :=
            (runFrom_cons_throw_world step index carried input rest houtcome).symm.trans returned
          cases same

/-- **Success at the level of world tokens.** The sequence returns `.ok (records, final)` from
token `s` with token `s'` exactly when the steps form that chronology. -/
theorem runFrom_ok_iff (step : Carried → Input → IO (Except Failure (Record × Carried)))
    (index : Nat) (carried : Carried) (inputs : List Input) (s s' : Void IO.RealWorld)
    (records : List Record) (final : Carried) :
    runFrom step index carried inputs s = EST.Out.ok (.ok (records, final)) s' ↔
      SequenceTrace step carried inputs s records final s' :=
  ⟨trace_of_runFrom step inputs index carried s s' records final,
    fun trace => runFrom_of_trace step trace index⟩

/-! #### A returned failure -/

theorem runFrom_of_trace_failure
    (step : Carried → Input → IO (Except Failure (Record × Carried))) {carried : Carried}
    {done : List Input} {s : Void IO.RealWorld} {records : List Record} {reached : Carried}
    {s₁ : Void IO.RealWorld} (trace : SequenceTrace step carried done s records reached s₁) :
    ∀ (failing : Input) (remaining : List Input) (s' : Void IO.RealWorld) (failure : Failure),
      step reached failing s₁ = EST.Out.ok (.error failure) s' →
      ∀ index : Nat, runFrom step index carried (done ++ failing :: remaining) s =
        EST.Out.ok (.error { index := index + done.length, failure := failure }) s' := by
  induction trace with
  | nil carried s =>
      intro failing remaining s' failure hfail index
      first
        | exact runFrom_cons_failure_world step index carried failing remaining hfail
        | (simp only [List.nil_append, List.length_nil, Nat.add_zero]
           exact runFrom_cons_failure_world step index carried failing remaining hfail)
  | cons hstep _ ih =>
      intro failing remaining s' failure hfail index
      have tail := ih failing remaining s' failure hfail (index + 1)
      have hindex : ∀ (input : Input) (rest : List Input),
          index + (input :: rest).length = index + 1 + rest.length := by
        intro input rest
        rw [List.length_cons]
        omega
      rw [hindex]
      exact runFrom_cons_ok_ok_world step index _ _ _ hstep tail

theorem failure_of_runFrom (step : Carried → Input → IO (Except Failure (Record × Carried))) :
    ∀ (inputs : List Input) (index : Nat) (carried : Carried) (s s' : Void IO.RealWorld)
      (position : Nat) (failure : Failure),
      runFrom step index carried inputs s =
          EST.Out.ok (.error { index := position, failure := failure }) s' →
      ∃ (done : List Input) (failing : Input) (remaining : List Input) (records : List Record)
        (reached : Carried) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = index + done.length ∧
        SequenceTrace step carried done s records reached s₁ ∧
        step reached failing s₁ = EST.Out.ok (.error failure) s' := by
  intro inputs
  induction inputs with
  | nil =>
      intro index carried s s' position failure returned
      rw [runFrom_nil] at returned
      have same : (EST.Out.ok (.ok ([], carried)) s :
          EST.Out IO.Error IO.RealWorld
            (Except (SequenceFailure Failure) (List Record × Carried))) =
          EST.Out.ok (.error { index := position, failure := failure }) s' := returned
      cases same
  | cons input rest ih =>
      intro index carried s s' position failure returned
      obtain ⟨outcome, houtcome⟩ : ∃ outcome, step carried input s = outcome := ⟨_, rfl⟩
      cases outcome with
      | ok result s₁ =>
          cases result with
          | error failure' =>
              have same : (EST.Out.ok (.error { index := index, failure := failure' }) s₁ :
                  EST.Out IO.Error IO.RealWorld
                    (Except (SequenceFailure Failure) (List Record × Carried))) =
                  EST.Out.ok (.error { index := position, failure := failure }) s' :=
                (runFrom_cons_failure_world step index carried input rest houtcome).symm.trans
                  returned
              injection same with hvalue htoken
              have hrecord : ({ index := index, failure := failure' } : SequenceFailure Failure) =
                  { index := position, failure := failure } := Except.error.inj hvalue
              injection hrecord with hposition hfailure
              subst hposition
              subst hfailure
              subst htoken
              exact ⟨[], input, rest, [], carried, s, rfl, rfl, SequenceTrace.nil carried s,
                houtcome⟩
          | ok produced =>
              obtain ⟨record, next⟩ := produced
              obtain ⟨tailOutcome, htail⟩ :
                  ∃ outcome, runFrom step (index + 1) next rest s₁ = outcome := ⟨_, rfl⟩
              cases tailOutcome with
              | ok tail s₂ =>
                  have same : (EST.Out.ok (prependRecord record tail) s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.ok (.error { index := position, failure := failure }) s' :=
                    (runFrom_cons_ok_ok_world step index carried input rest houtcome
                      htail).symm.trans returned
                  injection same with hvalue htoken
                  cases tail with
                  | ok done =>
                      have impossible : (Except.ok (record :: done.1, done.2) :
                          Except (SequenceFailure Failure) (List Record × Carried)) =
                          .error { index := position, failure := failure } := hvalue
                      cases impossible
                  | error tailFailure =>
                      have hsame : tailFailure = { index := position, failure := failure } :=
                        Except.error.inj hvalue
                      subst hsame
                      subst htoken
                      obtain ⟨done, failing, remaining, records, reached, s₃, hrest, hposition,
                        trace, hfail⟩ := ih (index + 1) next s₁ _ position failure htail
                      refine ⟨input :: done, failing, remaining, record :: records, reached, s₃,
                        ?_, ?_, SequenceTrace.cons houtcome trace, hfail⟩
                      · rw [hrest, List.cons_append]
                      · rw [List.length_cons]
                        omega
              | error e s₂ =>
                  have same : (EST.Out.error e s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.ok (.error { index := position, failure := failure }) s' :=
                    (runFrom_cons_ok_throw_world step index carried input rest houtcome
                      htail).symm.trans returned
                  cases same
      | error e s₁ =>
          have same : (EST.Out.error e s₁ :
              EST.Out IO.Error IO.RealWorld
                (Except (SequenceFailure Failure) (List Record × Carried))) =
              EST.Out.ok (.error { index := position, failure := failure }) s' :=
            (runFrom_cons_throw_world step index carried input rest houtcome).symm.trans returned
          cases same

/-- **A returned failure at the level of world tokens.** The sequence returns the failure
`failure` at position `position` exactly when the inputs before the failing one ran successfully
as a chronology from `s`, and the failing step, on the carried value and from the token that
chronology left, returned `failure` with the sequence's final token. Later inputs do not occur. -/
theorem runFrom_failure_iff (step : Carried → Input → IO (Except Failure (Record × Carried)))
    (index : Nat) (carried : Carried) (inputs : List Input) (s s' : Void IO.RealWorld)
    (position : Nat) (failure : Failure) :
    runFrom step index carried inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List Input) (failing : Input) (remaining : List Input) (records : List Record)
        (reached : Carried) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = index + done.length ∧
        SequenceTrace step carried done s records reached s₁ ∧
        step reached failing s₁ = EST.Out.ok (.error failure) s' := by
  constructor
  · exact failure_of_runFrom step inputs index carried s s' position failure
  · rintro ⟨done, failing, remaining, records, reached, s₁, rfl, rfl, trace, hfail⟩
    exact runFrom_of_trace_failure step trace failing remaining s' failure hfail index

/-! #### A thrown error -/

theorem runFrom_of_trace_throw (step : Carried → Input → IO (Except Failure (Record × Carried)))
    {carried : Carried} {done : List Input} {s : Void IO.RealWorld} {records : List Record}
    {reached : Carried} {s₁ : Void IO.RealWorld}
    (trace : SequenceTrace step carried done s records reached s₁) :
    ∀ (failing : Input) (remaining : List Input) (s' : Void IO.RealWorld) (e : IO.Error),
      step reached failing s₁ = EST.Out.error e s' →
      ∀ index : Nat, runFrom step index carried (done ++ failing :: remaining) s =
        EST.Out.error e s' := by
  induction trace with
  | nil carried s =>
      intro failing remaining s' e hfail index
      exact runFrom_cons_throw_world step index carried failing remaining hfail
  | cons hstep _ ih =>
      intro failing remaining s' e hfail index
      exact runFrom_cons_ok_throw_world step index _ _ _ hstep
        (ih failing remaining s' e hfail (index + 1))

theorem throw_of_runFrom (step : Carried → Input → IO (Except Failure (Record × Carried))) :
    ∀ (inputs : List Input) (index : Nat) (carried : Carried) (s s' : Void IO.RealWorld)
      (e : IO.Error),
      runFrom step index carried inputs s = EST.Out.error e s' →
      ∃ (done : List Input) (failing : Input) (remaining : List Input) (records : List Record)
        (reached : Carried) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        SequenceTrace step carried done s records reached s₁ ∧
        step reached failing s₁ = EST.Out.error e s' := by
  intro inputs
  induction inputs with
  | nil =>
      intro index carried s s' e returned
      rw [runFrom_nil] at returned
      have same : (EST.Out.ok (.ok ([], carried)) s :
          EST.Out IO.Error IO.RealWorld
            (Except (SequenceFailure Failure) (List Record × Carried))) =
          EST.Out.error e s' := returned
      cases same
  | cons input rest ih =>
      intro index carried s s' e returned
      obtain ⟨outcome, houtcome⟩ : ∃ outcome, step carried input s = outcome := ⟨_, rfl⟩
      cases outcome with
      | ok result s₁ =>
          cases result with
          | error failure =>
              have same : (EST.Out.ok (.error { index := index, failure := failure }) s₁ :
                  EST.Out IO.Error IO.RealWorld
                    (Except (SequenceFailure Failure) (List Record × Carried))) =
                  EST.Out.error e s' :=
                (runFrom_cons_failure_world step index carried input rest houtcome).symm.trans
                  returned
              cases same
          | ok produced =>
              obtain ⟨record, next⟩ := produced
              obtain ⟨tailOutcome, htail⟩ :
                  ∃ outcome, runFrom step (index + 1) next rest s₁ = outcome := ⟨_, rfl⟩
              cases tailOutcome with
              | ok tail s₂ =>
                  have same : (EST.Out.ok (prependRecord record tail) s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.error e s' :=
                    (runFrom_cons_ok_ok_world step index carried input rest houtcome
                      htail).symm.trans returned
                  cases same
              | error e₂ s₂ =>
                  have same : (EST.Out.error e₂ s₂ :
                      EST.Out IO.Error IO.RealWorld
                        (Except (SequenceFailure Failure) (List Record × Carried))) =
                      EST.Out.error e s' :=
                    (runFrom_cons_ok_throw_world step index carried input rest houtcome
                      htail).symm.trans returned
                  injection same with herror htoken
                  subst herror
                  subst htoken
                  obtain ⟨done, failing, remaining, records, reached, s₃, hrest, trace, hfail⟩ :=
                    ih (index + 1) next s₁ _ _ htail
                  exact ⟨input :: done, failing, remaining, record :: records, reached, s₃,
                    by rw [hrest, List.cons_append], SequenceTrace.cons houtcome trace, hfail⟩
      | error e₂ s₁ =>
          have same : (EST.Out.error e₂ s₁ :
              EST.Out IO.Error IO.RealWorld
                (Except (SequenceFailure Failure) (List Record × Carried))) =
              EST.Out.error e s' :=
            (runFrom_cons_throw_world step index carried input rest houtcome).symm.trans returned
          injection same with herror htoken
          subst herror
          subst htoken
          exact ⟨[], input, rest, [], carried, s, rfl, SequenceTrace.nil carried s, houtcome⟩

/-- **A thrown error at the level of world tokens.** The sequence throws `e` with final token `s'`
exactly when a prefix of the inputs ran successfully as a chronology from `s`, and the next step,
on the carried value and from the token that chronology left, threw `e` with token `s'`. The
error is the step's own error: it is not converted into a returned failure. -/
theorem runFrom_throw_iff (step : Carried → Input → IO (Except Failure (Record × Carried)))
    (index : Nat) (carried : Carried) (inputs : List Input) (s s' : Void IO.RealWorld)
    (e : IO.Error) :
    runFrom step index carried inputs s = EST.Out.error e s' ↔
      ∃ (done : List Input) (failing : Input) (remaining : List Input) (records : List Record)
        (reached : Carried) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        SequenceTrace step carried done s records reached s₁ ∧
        step reached failing s₁ = EST.Out.error e s' := by
  constructor
  · exact throw_of_runFrom step inputs index carried s s' e
  · rintro ⟨done, failing, remaining, records, reached, s₁, rfl, trace, hfail⟩
    exact runFrom_of_trace_throw step trace failing remaining s' e hfail index

end Generic

/-! ### The classifier sequence -/

/-- One supplied batch: a positive size, its own images and labels, and the explicitly supplied
block selection and environment of this batch. -/
structure BatchInput (Δ : Type) where
  /-- The batch size. -/
  size : Nat
  /-- The batch size is positive. -/
  positive : 0 < size
  /-- The block selection of this batch. -/
  sel : ModernShakeClassifier.BlockSelection Binary32 Δ size
  /-- The environment of this batch. -/
  env : Δ
  /-- The images of this batch. -/
  images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape size)
  /-- The labels of this batch. -/
  labels : Fin size → Fin 10

/-- A carried state over a shape family `shapes`: a positive batch size, and at that size the
parameter and buffer tensors and the optimizer states, both indexed by `shapes size positive`.

The structure is declared over an abstract shape family, like the accepted `BatchResult`, so that
its declaration and its automatically generated constructions never elaborate or compare a
concrete shape list. `TrainingState` is its classifier specialization. -/
structure SizedState (shapes : (B : Nat) → 0 < B → List Shape)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) where
  /-- The batch size at which the state is typed. -/
  size : Nat
  /-- The batch size is positive. -/
  positive : 0 < size
  /-- The parameter and buffer tensors, in the order of `shapes size positive`. -/
  tensors : TorchLean.TensorPack Binary32 (shapes size positive)
  /-- The optimizer states, in the same order. -/
  optimizerStates : StateList State Binary32 (shapes size positive)

/-- The state carried between classifier batches: `SizedState` at the exact classifier shape
family. Its fields are a positive batch size `size`, the tensors
`TensorPack Binary32 (classifierShapes size positive cfg)` and the optimizer states
`StateList State Binary32 (classifierShapes size positive cfg)`, up to beta reduction of the
family. Field access and structure-instance notation reach `SizedState` through this reducible
abbreviation. -/
abbrev TrainingState (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) : Type :=
  SizedState (fun B hB => ModernShakeClassifier.classifierShapes B hB cfg) State

/-- The record of one successful batch: its size and the binary32 loss returned by its
objective. -/
structure StepRecord where
  /-- The batch's size. -/
  size : Nat
  /-- The loss returned by the batch's objective (`BatchResult.loss`). -/
  loss : TorchLean.Tensor Binary32 Shape.scalar

/-- A method's optimizer phase at one batch: given the batch, the tensors and the optimizer states
supplied to it, the function from the observe phase's record to the optimizer's result. -/
abbrev BatchOptimize (Δ : Type) (cfg : ModernShakeClassifier.ClassifierConfig)
    (State : (α : Type) → [TorchLean.Storage α] → Shape → Type) : Type :=
  (input : BatchInput Δ) →
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) →
    StateList State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg) →
    ClassifierObserved input.size input.positive cfg input.sel input.env tensors input.images
      input.labels →
    Except String
      (OptimizerOutput State Binary32
        (ModernShakeClassifier.classifierShapes input.size input.positive cfg))

/-- A method's batch action: the `IO` action of one batch on the supplied tensors and optimizer
states, returning a batch failure or a `BatchResult` of `optimize`. -/
abbrev BatchAction {Δ : Type} {cfg : ModernShakeClassifier.ClassifierConfig}
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (optimize : BatchOptimize Δ cfg State) : Type :=
  (input : BatchInput Δ) →
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) →
    (states : StateList State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) →
    IO (Except BatchFailure (BatchResult (optimize input tensors states)))

section Step

variable {Δ : Type} {cfg : ModernShakeClassifier.ClassifierConfig}
  {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}

/-- The tensors supplied to a batch: the carried tensors, transported by the accepted
`ModernClassifierStateTransport.transport` to the batch's size. -/
def suppliedTensors (current : TrainingState cfg State) (input : BatchInput Δ) :
    TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg) :=
  ModernClassifierStateTransport.transport input.size input.positive current.tensors

/-- The optimizer states supplied to a batch: the carried states, transported by the accepted
`ModernClassifierOptimizerTransport.transportStates` to the batch's size. -/
def suppliedStates (current : TrainingState cfg State) (input : BatchInput Δ) :
    StateList State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg) :=
  ModernClassifierOptimizerTransport.transportStates input.size input.positive
    current.optimizerStates

/-- The record and the next carried state of one batch result. A failure is kept unchanged. A
successful batch records its size and its objective's loss (`BatchResult.loss`), and is carried by
its returned tensors and optimizer states (`BatchResult.tensors`, `BatchResult.optimizerStates`)
at its size. -/
def recordBatch (optimize : BatchOptimize Δ cfg State) {input : BatchInput Δ}
    {tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)}
    {states : StateList State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)} :
    Except BatchFailure (BatchResult (optimize input tensors states)) →
      Except BatchFailure (StepRecord × TrainingState cfg State)
  | .error failure => .error failure
  | .ok batch =>
      .ok ({ size := input.size, loss := batch.loss },
        { size := input.size, positive := input.positive, tensors := batch.tensors,
          optimizerStates := batch.optimizerStates })

/-- **One batch of the sequence.** The method's `action` on the batch, with the carried tensors
and the carried optimizer states transported to the batch's size; then `recordBatch`. -/
def batchStep (optimize : BatchOptimize Δ cfg State) (action : BatchAction optimize)
    (current : TrainingState cfg State) (input : BatchInput Δ) :
    IO (Except BatchFailure (StepRecord × TrainingState cfg State)) :=
  action input (suppliedTensors current input) (suppliedStates current input) >>= fun result =>
    pure (recordBatch optimize result)

theorem batchStep_eq (optimize : BatchOptimize Δ cfg State) (action : BatchAction optimize)
    (current : TrainingState cfg State) (input : BatchInput Δ) :
    batchStep optimize action current input =
      (action input (suppliedTensors current input) (suppliedStates current input) >>=
        fun result => pure (recordBatch optimize result)) :=
  rfl

/-- A batch step succeeds exactly when the action, on the transported state, returns a successful
batch from the same world token with the same world-token result; the record is that batch's size
and loss, and the next state is built from its returned tensors and optimizer states. -/
theorem batchStep_ok_iff (optimize : BatchOptimize Δ cfg State) (action : BatchAction optimize)
    (current : TrainingState cfg State) (input : BatchInput Δ) (s s₁ : Void IO.RealWorld)
    (record : StepRecord) (next : TrainingState cfg State) :
    batchStep optimize action current input s = EST.Out.ok (.ok (record, next)) s₁ ↔
      ∃ batch : BatchResult
          (optimize input (suppliedTensors current input) (suppliedStates current input)),
        action input (suppliedTensors current input) (suppliedStates current input) s =
          EST.Out.ok (.ok batch) s₁ ∧
        record = { size := input.size, loss := batch.loss } ∧
        next =
          { size := input.size, positive := input.positive, tensors := batch.tensors,
            optimizerStates := batch.optimizerStates } := by
  constructor
  · intro stepped
    rw [batchStep_eq] at stepped
    obtain ⟨outcome, houtcome⟩ : ∃ outcome,
        action input (suppliedTensors current input) (suppliedStates current input) s =
          outcome := ⟨_, rfl⟩
    cases outcome with
    | ok result s₂ =>
        have same : (EST.Out.ok (recordBatch optimize result) s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.ok (.ok (record, next)) s₁ :=
          (io_bind_ok (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        injection same with hvalue htoken
        subst htoken
        cases result with
        | error failure =>
            have impossible : (Except.error failure :
                Except BatchFailure (StepRecord × TrainingState cfg State)) =
                .ok (record, next) := hvalue
            cases impossible
        | ok batch =>
            have hpair :
                (({ size := input.size, loss := batch.loss } : StepRecord),
                  ({ size := input.size, positive := input.positive, tensors := batch.tensors,
                     optimizerStates := batch.optimizerStates } : TrainingState cfg State)) =
                (record, next) := Except.ok.inj hvalue
            injection hpair with hrecord hnext
            exact ⟨batch, houtcome, hrecord.symm, hnext.symm⟩
    | error e s₂ =>
        have same : (EST.Out.error e s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.ok (.ok (record, next)) s₁ :=
          (io_bind_error (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        cases same
  · rintro ⟨batch, haction, rfl, rfl⟩
    rw [batchStep_eq]
    exact io_bind_ok haction

/-- A batch step returns a failure exactly when the action, on the transported state, returns the
same failure with the same world-token result. -/
theorem batchStep_failure_iff (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) (current : TrainingState cfg State) (input : BatchInput Δ)
    (s s₁ : Void IO.RealWorld) (failure : BatchFailure) :
    batchStep optimize action current input s = EST.Out.ok (.error failure) s₁ ↔
      action input (suppliedTensors current input) (suppliedStates current input) s =
        EST.Out.ok (.error failure) s₁ := by
  constructor
  · intro stepped
    rw [batchStep_eq] at stepped
    obtain ⟨outcome, houtcome⟩ : ∃ outcome,
        action input (suppliedTensors current input) (suppliedStates current input) s =
          outcome := ⟨_, rfl⟩
    cases outcome with
    | ok result s₂ =>
        have same : (EST.Out.ok (recordBatch optimize result) s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.ok (.error failure) s₁ :=
          (io_bind_ok (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        injection same with hvalue htoken
        subst htoken
        cases result with
        | error failure' =>
            have hsame : failure' = failure := Except.error.inj hvalue
            subst hsame
            exact houtcome
        | ok batch =>
            have impossible : (Except.ok _ :
                Except BatchFailure (StepRecord × TrainingState cfg State)) =
                .error failure := hvalue
            cases impossible
    | error e s₂ =>
        have same : (EST.Out.error e s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.ok (.error failure) s₁ :=
          (io_bind_error (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        cases same
  · intro failed
    rw [batchStep_eq]
    exact io_bind_ok failed

/-- A batch step throws exactly when the action, on the transported state, throws the same error
with the same world-token result: nothing is caught. -/
theorem batchStep_throw_iff (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) (current : TrainingState cfg State) (input : BatchInput Δ)
    (s s₁ : Void IO.RealWorld) (e : IO.Error) :
    batchStep optimize action current input s = EST.Out.error e s₁ ↔
      action input (suppliedTensors current input) (suppliedStates current input) s =
        EST.Out.error e s₁ := by
  constructor
  · intro stepped
    rw [batchStep_eq] at stepped
    obtain ⟨outcome, houtcome⟩ : ∃ outcome,
        action input (suppliedTensors current input) (suppliedStates current input) s =
          outcome := ⟨_, rfl⟩
    cases outcome with
    | ok result s₂ =>
        have same : (EST.Out.ok (recordBatch optimize result) s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.error e s₁ :=
          (io_bind_ok (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        cases same
    | error e₂ s₂ =>
        have same : (EST.Out.error e₂ s₂ :
            EST.Out IO.Error IO.RealWorld
              (Except BatchFailure (StepRecord × TrainingState cfg State))) =
            EST.Out.error e s₁ :=
          (io_bind_error (f := fun result => pure (recordBatch optimize result))
            houtcome).symm.trans stepped
        injection same with herror htoken
        subst herror
        subst htoken
        exact houtcome
  · intro failed
    rw [batchStep_eq]
    exact io_bind_error failed

/-- **The chronology of the classifier sequence.** From world token `s` and the carried state
`start`, the batches `inputs` ran in order: each batch's actual action ran on the tensors and
optimizer states returned by the batch before it (for the first batch, `start`), transported to
this batch's size, from the world token the batch before it returned, and returned a successful
batch. The records are each batch's size and loss, in order. The final state holds the last
batch's returned tensors and optimizer states, and `s'` is the last returned world token. -/
inductive Chronology (optimize : BatchOptimize Δ cfg State) (action : BatchAction optimize) :
    TrainingState cfg State → List (BatchInput Δ) → Void IO.RealWorld → List StepRecord →
      TrainingState cfg State → Void IO.RealWorld → Prop
  /-- No batches: no records; the state and the world token are unchanged. -/
  | nil (current : TrainingState cfg State) (s : Void IO.RealWorld) :
      Chronology optimize action current [] s [] current s
  /-- The action on the first batch, with the transported current state, returns `batch` from
  token `s` with token `s₁`; the remaining batches continue from `batch`'s returned state. -/
  | cons {current : TrainingState cfg State} {input : BatchInput Δ}
      {rest : List (BatchInput Δ)} {s s₁ s' : Void IO.RealWorld} {records : List StepRecord}
      {final : TrainingState cfg State}
      (batch : BatchResult
        (optimize input (suppliedTensors current input) (suppliedStates current input))) :
      action input (suppliedTensors current input) (suppliedStates current input) s =
          EST.Out.ok (.ok batch) s₁ →
      Chronology optimize action
          { size := input.size, positive := input.positive, tensors := batch.tensors,
            optimizerStates := batch.optimizerStates }
          rest s₁ records final s' →
      Chronology optimize action current (input :: rest) s
        ({ size := input.size, loss := batch.loss } :: records) final s'

/-- One record per batch. -/
theorem Chronology.length_eq {optimize : BatchOptimize Δ cfg State}
    {action : BatchAction optimize} {start : TrainingState cfg State}
    {inputs : List (BatchInput Δ)} {s s' : Void IO.RealWorld} {records : List StepRecord}
    {final : TrainingState cfg State}
    (chronology : Chronology optimize action start inputs s records final s') :
    records.length = inputs.length := by
  induction chronology with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (fun k : Nat => k + 1) ih

/-- The recorded sizes are the sizes of the supplied batches, in order. -/
theorem Chronology.sizes {optimize : BatchOptimize Δ cfg State}
    {action : BatchAction optimize} {start : TrainingState cfg State}
    {inputs : List (BatchInput Δ)} {s s' : Void IO.RealWorld} {records : List StepRecord}
    {final : TrainingState cfg State}
    (chronology : Chronology optimize action start inputs s records final s') :
    records.map StepRecord.size = inputs.map BatchInput.size := by
  induction chronology with
  | nil => rfl
  | cons _ _ _ ih => exact congrArg (List.cons _) ih

/-- **An invariant along the chronology.** A property of the carried state, indexed by a counter,
that every successful batch carries from the state before it to the state after it (with the
counter advanced by one) holds at the end, with the counter advanced by the number of batches. -/
theorem Chronology.invariant {optimize : BatchOptimize Δ cfg State}
    {action : BatchAction optimize} (P : Nat → TrainingState cfg State → Prop)
    (preserved : ∀ (t : Nat) (current : TrainingState cfg State) (input : BatchInput Δ)
      (batch : BatchResult
        (optimize input (suppliedTensors current input) (suppliedStates current input))),
      P t current →
        P (t + 1)
          { size := input.size, positive := input.positive, tensors := batch.tensors,
            optimizerStates := batch.optimizerStates })
    {start : TrainingState cfg State} {inputs : List (BatchInput Δ)}
    {s s' : Void IO.RealWorld} {records : List StepRecord} {final : TrainingState cfg State}
    (chronology : Chronology optimize action start inputs s records final s') :
    ∀ t : Nat, P t start → P (t + records.length) final := by
  induction chronology with
  | nil current s =>
      intro t holds
      exact holds
  | cons batch _ _ ih =>
      intro t holds
      have next := ih (t + 1) (preserved t _ _ batch holds)
      have hlength : ∀ (record : StepRecord) (rest : List StepRecord),
          t + (record :: rest).length = t + 1 + rest.length := by
        intro record rest
        rw [List.length_cons]
        omega
      rw [hlength]
      exact next

theorem chronology_of_trace (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) {start : TrainingState cfg State}
    {inputs : List (BatchInput Δ)} {s s' : Void IO.RealWorld} {records : List StepRecord}
    {final : TrainingState cfg State}
    (trace : SequenceTrace (batchStep optimize action) start inputs s records final s') :
    Chronology optimize action start inputs s records final s' := by
  induction trace with
  | nil current s => exact Chronology.nil current s
  | cons hstep _ ih =>
      obtain ⟨batch, haction, hrecord, hnext⟩ :=
        (batchStep_ok_iff optimize action _ _ _ _ _ _).1 hstep
      subst hrecord
      subst hnext
      exact Chronology.cons batch haction ih

theorem trace_of_chronology (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) {start : TrainingState cfg State}
    {inputs : List (BatchInput Δ)} {s s' : Void IO.RealWorld} {records : List StepRecord}
    {final : TrainingState cfg State}
    (chronology : Chronology optimize action start inputs s records final s') :
    SequenceTrace (batchStep optimize action) start inputs s records final s' := by
  induction chronology with
  | nil current s => exact SequenceTrace.nil current s
  | cons batch haction _ ih =>
      have hstep := (batchStep_ok_iff optimize action _ _ _ _ _ _).2 ⟨batch, haction, rfl, rfl⟩
      exact SequenceTrace.cons hstep ih

/-- **Success of the classifier sequence**, for any method: exactly a chronology. -/
theorem sequence_ok_iff (optimize : BatchOptimize Δ cfg State) (action : BatchAction optimize)
    (start : TrainingState cfg State) (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld)
    (records : List StepRecord) (final : TrainingState cfg State) :
    runFrom (batchStep optimize action) 0 start inputs s =
        EST.Out.ok (.ok (records, final)) s' ↔
      Chronology optimize action start inputs s records final s' :=
  (runFrom_ok_iff (batchStep optimize action) 0 start inputs s s' records final).trans
    ⟨chronology_of_trace optimize action, trace_of_chronology optimize action⟩

/-- **A returned failure of the classifier sequence**, for any method: the batches before the
failing one form a chronology, and the failing batch's action, on the state they returned
transported to its size and from the token they left, returned the same failure. -/
theorem sequence_failure_iff (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) (start : TrainingState cfg State)
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    runFrom (batchStep optimize action) 0 start inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg State) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = done.length ∧
        Chronology optimize action start done s records reached s₁ ∧
        action failing (suppliedTensors reached failing) (suppliedStates reached failing) s₁ =
          EST.Out.ok (.error failure) s' := by
  refine (runFrom_failure_iff (batchStep optimize action) 0 start inputs s s' position
    failure).trans ?_
  constructor
  · rintro ⟨done, failing, remaining, records, reached, s₁, hinputs, hposition, trace, hfail⟩
    refine ⟨done, failing, remaining, records, reached, s₁, hinputs, ?_,
      chronology_of_trace optimize action trace,
      (batchStep_failure_iff optimize action reached failing s₁ s' failure).1 hfail⟩
    omega
  · rintro ⟨done, failing, remaining, records, reached, s₁, hinputs, hposition, chronology,
      hfail⟩
    refine ⟨done, failing, remaining, records, reached, s₁, hinputs, ?_,
      trace_of_chronology optimize action chronology,
      (batchStep_failure_iff optimize action reached failing s₁ s' failure).2 hfail⟩
    omega

/-- **A thrown error of the classifier sequence**, for any method: a prefix of the batches forms a
chronology, and the next batch's action, on the state they returned transported to its size and
from the token they left, threw the same error with the same world-token result. -/
theorem sequence_throw_iff (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) (start : TrainingState cfg State)
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (e : IO.Error) :
    runFrom (batchStep optimize action) 0 start inputs s = EST.Out.error e s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg State) (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        Chronology optimize action start done s records reached s₁ ∧
        action failing (suppliedTensors reached failing) (suppliedStates reached failing) s₁ =
          EST.Out.error e s' := by
  refine (runFrom_throw_iff (batchStep optimize action) 0 start inputs s s' e).trans ?_
  constructor
  · rintro ⟨done, failing, remaining, records, reached, s₁, hinputs, trace, hfail⟩
    exact ⟨done, failing, remaining, records, reached, s₁, hinputs,
      chronology_of_trace optimize action trace,
      (batchStep_throw_iff optimize action reached failing s₁ s' e).1 hfail⟩
  · rintro ⟨done, failing, remaining, records, reached, s₁, hinputs, chronology, hfail⟩
    exact ⟨done, failing, remaining, records, reached, s₁, hinputs,
      trace_of_chronology optimize action chronology,
      (batchStep_throw_iff optimize action reached failing s₁ s' e).2 hfail⟩

/-- The whole sequence's possible successful returns, in the pinned `IO` relation: exactly the
chronologies from some world token. -/
theorem sequence_canReturn_ok_iff (optimize : BatchOptimize Δ cfg State)
    (action : BatchAction optimize) (start : TrainingState cfg State)
    (inputs : List (BatchInput Δ)) (records : List StepRecord) (final : TrainingState cfg State) :
    MonadAttach.CanReturn (runFrom (batchStep optimize action) 0 start inputs)
        (.ok (records, final)) ↔
      ∃ s s' : Void IO.RealWorld, Chronology optimize action start inputs s records final s' := by
  rw [canReturn_io_iff]
  constructor
  · rintro ⟨s, s', returned⟩
    exact ⟨s, s', (sequence_ok_iff optimize action start inputs s s' records final).1 returned⟩
  · rintro ⟨s, s', chronology⟩
    exact ⟨s, s', (sequence_ok_iff optimize action start inputs s s' records final).2 chronology⟩

end Step

/-! ### The four designated methods -/

section Methods

variable {Δ : Type} (cfg : ModernShakeClassifier.ClassifierConfig)

/-! #### Coupled-L2 Adam -/

/-- The coupled-L2 Adam optimizer phase: `observedAdam lam` with the supplied states. -/
abbrev adamOptimize (lam : Binary32) : BatchOptimize Δ cfg (AdamFamily Binary32) :=
  fun _ _ states observed => observedAdam lam observed states

/-- The actual coupled-L2 Adam batch action at the batch's own size. -/
def adamAction (lam : Binary32) : BatchAction (adamOptimize (Δ := Δ) cfg lam) :=
  fun input tensors states =>
    adamBatch input.size input.positive cfg input.sel input.env tensors input.images input.labels
      lam states

/-- The delivered action is the accepted `adamBatch`. -/
theorem adamAction_eq (lam : Binary32) (input : BatchInput Δ)
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg))
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) :
    adamAction cfg lam input tensors states =
      adamBatch input.size input.positive cfg input.sel input.env tensors input.images
        input.labels lam states :=
  rfl

/-- **Coupled-L2 Adam over a supplied finite sequence of batches** from `start`, with `lam` fixed
for the whole sequence. -/
def adamSequence (lam : Binary32) (start : TrainingState cfg (AdamFamily Binary32))
    (inputs : List (BatchInput Δ)) :
    IO (Except (SequenceFailure BatchFailure)
      (List StepRecord × TrainingState cfg (AdamFamily Binary32))) :=
  runFrom (batchStep (adamOptimize (Δ := Δ) cfg lam) (adamAction cfg lam)) 0 start inputs

theorem adamSequence_ok_iff (lam : Binary32) (start : TrainingState cfg (AdamFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32)) :
    adamSequence cfg lam start inputs s = EST.Out.ok (.ok (records, final)) s' ↔
      Chronology (adamOptimize cfg lam) (adamAction cfg lam) start inputs s records final s' :=
  sequence_ok_iff (adamOptimize cfg lam) (adamAction cfg lam) start inputs s s' records final

theorem adamSequence_failure_iff (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (position : Nat) (failure : BatchFailure) :
    adamSequence cfg lam start inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg (AdamFamily Binary32))
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = done.length ∧
        Chronology (adamOptimize cfg lam) (adamAction cfg lam) start done s records reached s₁ ∧
        adamBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels lam
            (suppliedStates reached failing) s₁ =
          EST.Out.ok (.error failure) s' :=
  sequence_failure_iff (adamOptimize cfg lam) (adamAction cfg lam) start inputs s s' position
    failure

theorem adamSequence_throw_iff (lam : Binary32)
    (start : TrainingState cfg (AdamFamily Binary32)) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamSequence cfg lam start inputs s = EST.Out.error e s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg (AdamFamily Binary32))
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        Chronology (adamOptimize cfg lam) (adamAction cfg lam) start done s records reached s₁ ∧
        adamBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels lam
            (suppliedStates reached failing) s₁ =
          EST.Out.error e s' :=
  sequence_throw_iff (adamOptimize cfg lam) (adamAction cfg lam) start inputs s s' e

/-- The actual Adam updates keep the shared stored values and advance the common counter once per
batch, at the actual flags of each size (accepted `applyAdam_shared` and
`adamShared_transportStates`). -/
theorem adamSequence_shared (lam : Binary32) (start : TrainingState cfg (AdamFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamFamily Binary32))
    (returned : adamSequence cfg lam start inputs s = EST.Out.ok (.ok (records, final)) s')
    (setting : AdamSetting Binary32) (t : ℕ)
    (shared : AdamShared setting t
      (ModernShakeClassifier.classifierRequiresGrad start.size start.positive cfg)
      start.optimizerStates) :
    AdamShared setting (t + records.length)
      (ModernShakeClassifier.classifierRequiresGrad final.size final.positive cfg)
      final.optimizerStates := by
  refine Chronology.invariant (Δ := Δ) (cfg := cfg) (State := AdamFamily Binary32)
    (optimize := adamOptimize (Δ := Δ) cfg lam) (action := adamAction (Δ := Δ) cfg lam)
    (fun n (current : TrainingState cfg (AdamFamily Binary32)) =>
      AdamShared (R := Binary32) setting n
        (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
        (ss := ModernShakeClassifier.classifierShapes current.size current.positive cfg)
        current.optimizerStates)
    ?_
    ((adamSequence_ok_iff (Δ := Δ) cfg lam start inputs s s' records final).1 returned) t shared
  intro n current input batch holds
  have transported : AdamShared (R := Binary32) setting n
      (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
      (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
      (suppliedStates (Δ := Δ) (cfg := cfg) (State := AdamFamily Binary32) current input) :=
    ModernClassifierOptimizerTransport.adamShared_transportStates
      (R := Binary32) (B := current.size) (hB := current.positive) (cfg := cfg)
      input.size input.positive setting n current.optimizerStates holds
  have optimized := batch.optimized
  dsimp only [adamOptimize, observedAdam, classifierAdam] at optimized
  change AdamShared (R := Binary32) setting (n + 1)
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
    batch.output.optimizerStates
  exact applyAdam_shared (R := Binary32)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg) lam
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    batch.observed.run.after batch.observed.objective.directions
    (suppliedStates (Δ := Δ) (cfg := cfg) (State := AdamFamily Binary32) current input)
    batch.output optimized setting n transported

/-! #### AdamW -/

/-- The AdamW optimizer phase: `observedAdamW` with the supplied states. -/
abbrev adamWOptimize : BatchOptimize Δ cfg (AdamWFamily Binary32) :=
  fun _ _ states observed => observedAdamW observed states

/-- The actual AdamW batch action at the batch's own size. -/
def adamWAction : BatchAction (adamWOptimize (Δ := Δ) cfg) :=
  fun input tensors states =>
    adamWBatch input.size input.positive cfg input.sel input.env tensors input.images input.labels
      states

/-- The delivered action is the accepted `adamWBatch`. -/
theorem adamWAction_eq (input : BatchInput Δ)
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg))
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) :
    adamWAction cfg input tensors states =
      adamWBatch input.size input.positive cfg input.sel input.env tensors input.images
        input.labels states :=
  rfl

/-- **AdamW over a supplied finite sequence of batches** from `start`. -/
def adamWSequence (start : TrainingState cfg (AdamWFamily Binary32))
    (inputs : List (BatchInput Δ)) :
    IO (Except (SequenceFailure BatchFailure)
      (List StepRecord × TrainingState cfg (AdamWFamily Binary32))) :=
  runFrom (batchStep (adamWOptimize (Δ := Δ) cfg) (adamWAction cfg)) 0 start inputs

theorem adamWSequence_ok_iff (start : TrainingState cfg (AdamWFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32)) :
    adamWSequence cfg start inputs s = EST.Out.ok (.ok (records, final)) s' ↔
      Chronology (adamWOptimize cfg) (adamWAction cfg) start inputs s records final s' :=
  sequence_ok_iff (adamWOptimize cfg) (adamWAction cfg) start inputs s s' records final

theorem adamWSequence_failure_iff (start : TrainingState cfg (AdamWFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (position : Nat)
    (failure : BatchFailure) :
    adamWSequence cfg start inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg (AdamWFamily Binary32))
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = done.length ∧
        Chronology (adamWOptimize cfg) (adamWAction cfg) start done s records reached s₁ ∧
        adamWBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels
            (suppliedStates reached failing) s₁ =
          EST.Out.ok (.error failure) s' :=
  sequence_failure_iff (adamWOptimize cfg) (adamWAction cfg) start inputs s s' position failure

theorem adamWSequence_throw_iff (start : TrainingState cfg (AdamWFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (e : IO.Error) :
    adamWSequence cfg start inputs s = EST.Out.error e s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg (AdamWFamily Binary32))
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        Chronology (adamWOptimize cfg) (adamWAction cfg) start done s records reached s₁ ∧
        adamWBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels
            (suppliedStates reached failing) s₁ =
          EST.Out.error e s' :=
  sequence_throw_iff (adamWOptimize cfg) (adamWAction cfg) start inputs s s' e

/-- The actual AdamW updates keep the shared stored values and advance the common counter once
per batch, at the actual flags of each size (accepted `applyAdamW_shared` and
`adamWShared_transportStates`). -/
theorem adamWSequence_shared (start : TrainingState cfg (AdamWFamily Binary32))
    (inputs : List (BatchInput Δ)) (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg (AdamWFamily Binary32))
    (returned : adamWSequence cfg start inputs s = EST.Out.ok (.ok (records, final)) s')
    (setting : AdamWSetting Binary32) (t : ℕ)
    (shared : AdamWShared setting t
      (ModernShakeClassifier.classifierRequiresGrad start.size start.positive cfg)
      start.optimizerStates) :
    AdamWShared setting (t + records.length)
      (ModernShakeClassifier.classifierRequiresGrad final.size final.positive cfg)
      final.optimizerStates := by
  refine Chronology.invariant (Δ := Δ) (cfg := cfg) (State := AdamWFamily Binary32)
    (optimize := adamWOptimize (Δ := Δ) cfg) (action := adamWAction (Δ := Δ) cfg)
    (fun n (current : TrainingState cfg (AdamWFamily Binary32)) =>
      AdamWShared (R := Binary32) setting n
        (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
        (ss := ModernShakeClassifier.classifierShapes current.size current.positive cfg)
        current.optimizerStates)
    ?_
    ((adamWSequence_ok_iff (Δ := Δ) cfg start inputs s s' records final).1 returned) t shared
  intro n current input batch holds
  have transported : AdamWShared (R := Binary32) setting n
      (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
      (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
      (suppliedStates (Δ := Δ) (cfg := cfg) (State := AdamWFamily Binary32) current input) :=
    ModernClassifierOptimizerTransport.adamWShared_transportStates
      (R := Binary32) (B := current.size) (hB := current.positive) (cfg := cfg)
      input.size input.positive setting n current.optimizerStates holds
  have optimized := batch.optimized
  dsimp only [adamWOptimize, observedAdamW, classifierAdamW] at optimized
  change AdamWShared (R := Binary32) setting (n + 1)
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
    batch.output.optimizerStates
  exact applyAdamW_shared (R := Binary32)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    batch.observed.run.after batch.observed.objective.directions
    (suppliedStates (Δ := Δ) (cfg := cfg) (State := AdamWFamily Binary32) current input)
    batch.output optimized setting n transported

/-! #### Coupled SGD with momentum -/

/-- The coupled SGD optimizer phase: `observedSGD α lam η` with the supplied states. -/
abbrev sgdOptimize (α lam η : Binary32) : BatchOptimize Δ cfg Optim.MomentumSGD.State :=
  fun _ _ states observed => observedSGD α lam η observed states

/-- The actual coupled SGD batch action at the batch's own size. -/
def sgdAction (α lam η : Binary32) : BatchAction (sgdOptimize (Δ := Δ) cfg α lam η) :=
  fun input tensors states =>
    sgdBatch input.size input.positive cfg input.sel input.env tensors input.images input.labels
      α lam η states

/-- The delivered action is the accepted `sgdBatch`. -/
theorem sgdAction_eq (α lam η : Binary32) (input : BatchInput Δ)
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) :
    sgdAction cfg α lam η input tensors states =
      sgdBatch input.size input.positive cfg input.sel input.env tensors input.images
        input.labels α lam η states :=
  rfl

/-- **Coupled SGD over a supplied finite sequence of batches** from `start`, with `α`, `lam` and
`η` fixed for the whole sequence. -/
def sgdSequence (α lam η : Binary32) (start : TrainingState cfg Optim.MomentumSGD.State)
    (inputs : List (BatchInput Δ)) :
    IO (Except (SequenceFailure BatchFailure)
      (List StepRecord × TrainingState cfg Optim.MomentumSGD.State)) :=
  runFrom (batchStep (sgdOptimize (Δ := Δ) cfg α lam η) (sgdAction cfg α lam η)) 0 start inputs

theorem sgdSequence_ok_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) :
    sgdSequence cfg α lam η start inputs s = EST.Out.ok (.ok (records, final)) s' ↔
      Chronology (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start inputs s records final
        s' :=
  sequence_ok_iff (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start inputs s s' records
    final

theorem sgdSequence_failure_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (position : Nat) (failure : BatchFailure) :
    sgdSequence cfg α lam η start inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg Optim.MomentumSGD.State)
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = done.length ∧
        Chronology (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start done s records
          reached s₁ ∧
        sgdBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels α lam η
            (suppliedStates reached failing) s₁ =
          EST.Out.ok (.error failure) s' :=
  sequence_failure_iff (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start inputs s s'
    position failure

theorem sgdSequence_throw_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdSequence cfg α lam η start inputs s = EST.Out.error e s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg Optim.MomentumSGD.State)
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        Chronology (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start done s records
          reached s₁ ∧
        sgdBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels α lam η
            (suppliedStates reached failing) s₁ =
          EST.Out.error e s' :=
  sequence_throw_iff (sgdOptimize cfg α lam η) (sgdAction cfg α lam η) start inputs s s' e

/-- The actual coupled SGD updates keep the shared runtime rate and momentum at the actual flags
of each size (accepted `applySGD_shared` and `momentumShared_transportStates`). -/
theorem sgdSequence_shared (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State)
    (returned : sgdSequence cfg α lam η start inputs s = EST.Out.ok (.ok (records, final)) s')
    (lr β : Binary32)
    (shared : MomentumShared lr β
      (ModernShakeClassifier.classifierRequiresGrad start.size start.positive cfg)
      start.optimizerStates) :
    MomentumShared lr β
      (ModernShakeClassifier.classifierRequiresGrad final.size final.positive cfg)
      final.optimizerStates := by
  refine Chronology.invariant (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State)
    (optimize := sgdOptimize (Δ := Δ) cfg α lam η) (action := sgdAction (Δ := Δ) cfg α lam η)
    (fun _ (current : TrainingState cfg Optim.MomentumSGD.State) =>
      MomentumShared (R := Binary32) lr β
        (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
        (ss := ModernShakeClassifier.classifierShapes current.size current.positive cfg)
        current.optimizerStates)
    ?_
    ((sgdSequence_ok_iff (Δ := Δ) cfg α lam η start inputs s s' records final).1 returned) 0 shared
  intro n current input batch holds
  have transported : MomentumShared (R := Binary32) lr β
      (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
      (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
      (suppliedStates (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State) current input) :=
    ModernClassifierOptimizerTransport.momentumShared_transportStates
      (R := Binary32) (B := current.size) (hB := current.positive) (cfg := cfg)
      input.size input.positive lr β current.optimizerStates holds
  have optimized := batch.optimized
  dsimp only [sgdOptimize, observedSGD, classifierSGD] at optimized
  change MomentumShared (R := Binary32) lr β
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
    batch.output.optimizerStates
  exact applySGD_shared (R := Binary32)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg) α lam η
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    batch.observed.run.after batch.observed.objective.directions
    (suppliedStates (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State) current input)
    batch.output optimized lr β transported

/-! #### Decoupled SGDW with momentum -/

/-- The decoupled SGDW optimizer phase: `observedSGDW α lam η` with the supplied states. -/
abbrev sgdwOptimize (α lam η : Binary32) : BatchOptimize Δ cfg Optim.MomentumSGD.State :=
  fun _ _ states observed => observedSGDW α lam η observed states

/-- The actual decoupled SGDW batch action at the batch's own size. -/
def sgdwAction (α lam η : Binary32) : BatchAction (sgdwOptimize (Δ := Δ) cfg α lam η) :=
  fun input tensors states =>
    sgdwBatch input.size input.positive cfg input.sel input.env tensors input.images input.labels
      α lam η states

/-- The delivered action is the accepted `sgdwBatch`. -/
theorem sgdwAction_eq (α lam η : Binary32) (input : BatchInput Δ)
    (tensors : TorchLean.TensorPack Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg))
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes input.size input.positive cfg)) :
    sgdwAction cfg α lam η input tensors states =
      sgdwBatch input.size input.positive cfg input.sel input.env tensors input.images
        input.labels α lam η states :=
  rfl

/-- **Decoupled SGDW over a supplied finite sequence of batches** from `start`, with `α`, `lam`
and `η` fixed for the whole sequence. -/
def sgdwSequence (α lam η : Binary32) (start : TrainingState cfg Optim.MomentumSGD.State)
    (inputs : List (BatchInput Δ)) :
    IO (Except (SequenceFailure BatchFailure)
      (List StepRecord × TrainingState cfg Optim.MomentumSGD.State)) :=
  runFrom (batchStep (sgdwOptimize (Δ := Δ) cfg α lam η) (sgdwAction cfg α lam η)) 0 start inputs

theorem sgdwSequence_ok_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State) :
    sgdwSequence cfg α lam η start inputs s = EST.Out.ok (.ok (records, final)) s' ↔
      Chronology (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start inputs s records
        final s' :=
  sequence_ok_iff (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start inputs s s' records
    final

theorem sgdwSequence_failure_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (position : Nat) (failure : BatchFailure) :
    sgdwSequence cfg α lam η start inputs s =
        EST.Out.ok (.error { index := position, failure := failure }) s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg Optim.MomentumSGD.State)
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧ position = done.length ∧
        Chronology (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start done s records
          reached s₁ ∧
        sgdwBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels α lam η
            (suppliedStates reached failing) s₁ =
          EST.Out.ok (.error failure) s' :=
  sequence_failure_iff (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start inputs s s'
    position failure

theorem sgdwSequence_throw_iff (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (e : IO.Error) :
    sgdwSequence cfg α lam η start inputs s = EST.Out.error e s' ↔
      ∃ (done : List (BatchInput Δ)) (failing : BatchInput Δ) (remaining : List (BatchInput Δ))
        (records : List StepRecord) (reached : TrainingState cfg Optim.MomentumSGD.State)
        (s₁ : Void IO.RealWorld),
        inputs = done ++ failing :: remaining ∧
        Chronology (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start done s records
          reached s₁ ∧
        sgdwBatch failing.size failing.positive cfg failing.sel failing.env
            (suppliedTensors reached failing) failing.images failing.labels α lam η
            (suppliedStates reached failing) s₁ =
          EST.Out.error e s' :=
  sequence_throw_iff (sgdwOptimize cfg α lam η) (sgdwAction cfg α lam η) start inputs s s' e

/-- The actual decoupled SGDW updates keep the shared runtime rate and momentum at the actual
flags of each size (accepted `applySGDW_shared` and `momentumShared_transportStates`). -/
theorem sgdwSequence_shared (α lam η : Binary32)
    (start : TrainingState cfg Optim.MomentumSGD.State) (inputs : List (BatchInput Δ))
    (s s' : Void IO.RealWorld) (records : List StepRecord)
    (final : TrainingState cfg Optim.MomentumSGD.State)
    (returned : sgdwSequence cfg α lam η start inputs s = EST.Out.ok (.ok (records, final)) s')
    (lr β : Binary32)
    (shared : MomentumShared lr β
      (ModernShakeClassifier.classifierRequiresGrad start.size start.positive cfg)
      start.optimizerStates) :
    MomentumShared lr β
      (ModernShakeClassifier.classifierRequiresGrad final.size final.positive cfg)
      final.optimizerStates := by
  refine Chronology.invariant (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State)
    (optimize := sgdwOptimize (Δ := Δ) cfg α lam η) (action := sgdwAction (Δ := Δ) cfg α lam η)
    (fun _ (current : TrainingState cfg Optim.MomentumSGD.State) =>
      MomentumShared (R := Binary32) lr β
        (ModernShakeClassifier.classifierRequiresGrad current.size current.positive cfg)
        (ss := ModernShakeClassifier.classifierShapes current.size current.positive cfg)
        current.optimizerStates)
    ?_
    ((sgdwSequence_ok_iff (Δ := Δ) cfg α lam η start inputs s s' records final).1 returned) 0 shared
  intro n current input batch holds
  have transported : MomentumShared (R := Binary32) lr β
      (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
      (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
      (suppliedStates (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State) current input) :=
    ModernClassifierOptimizerTransport.momentumShared_transportStates
      (R := Binary32) (B := current.size) (hB := current.positive) (cfg := cfg)
      input.size input.positive lr β current.optimizerStates holds
  have optimized := batch.optimized
  dsimp only [sgdwOptimize, observedSGDW, classifierSGDW] at optimized
  change MomentumShared (R := Binary32) lr β
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg)
    batch.output.optimizerStates
  exact applySGDW_shared (R := Binary32)
    (ss := ModernShakeClassifier.classifierShapes input.size input.positive cfg) α lam η
    (ModernShakeClassifier.classifierRequiresGrad input.size input.positive cfg)
    batch.observed.run.after batch.observed.objective.directions
    (suppliedStates (Δ := Δ) (cfg := cfg) (State := Optim.MomentumSGD.State) current input)
    batch.output optimized lr β transported

end Methods

end ModernClassifierTrainingSequence
