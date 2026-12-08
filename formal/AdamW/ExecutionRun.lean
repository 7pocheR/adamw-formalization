import AdamW.ExecutionProgram
import AdamW.MatchedLoss

/-!
# Network semantics, choice traces, runs and the execution relation

A run of the designated program alternates the interpreted optimizer call and
trainer control with the network computation of the model files, and draws
random choices.

* `NetworkSemantics C σ ρ m N n classes` is the designated network
  computation: an abstract but fixed function of the network values of the
  options (`NetworkOptions`, the values that the model files and the
  evaluation read; no optimizer, schedule or run value), the environment and
  the network view of the input (`NetworkInput`: the training examples with
  their labels and the test examples without their labels). `σ` is the network's non-parameter state (for
  the released model, the running statistics of its batch-normalization
  layers, which every forward pass in training mode updates and which
  evaluation mode reads); `ρ` is the type of explicit random choices
  (augmentation, shake coefficients, any other draw, and machine choices such
  as the reduction order of floating-point sums). `initialization` gives the
  initial parameters and non-parameter state; `train` gives, for one optimizer
  call, the loss, the gradient (the update vector handed to the optimizer) and
  the next non-parameter state, from the parameters, the non-parameter state,
  the delivered batch and the call's choice; `evaluate` gives the ranked test
  predictions in evaluation mode from the parameters and the non-parameter
  state.
* `Context` fixes the program, the input, the environment, one network
  semantics shared by every run in the context, and the declared permitted
  set of delivered batch lists (`releasedLoader` for the released program).
  The network semantics is a field of the context, not a choice of a run.
* `ChoiceTrace` records the realized choices: the initialization choice and,
  for every epoch, the delivered batches, one choice per optimizer call and
  the evaluation choice. Losses, gradients, non-parameter states and
  predictions are not choices: the run computes them.
* `Context.runLog` and `Context.run` are total deterministic functions of the
  context, the options and the trace; they are `none` when the program does
  not interpret the options. The log records, for every optimizer call, the
  parameters and the non-parameter state that the network received, the
  batch, the choice, the loss, the gradient, the next non-parameter state and
  the rate and current decay of the control; for every epoch, the optimizer
  state and the non-parameter state after the epoch, the evaluation choice
  and the predictions.
* `Context.Permitted`: one epoch choice per configured epoch, one call choice
  per delivered batch, and every delivered batch list in the declared
  permitted set. `Context.Executes ctx o τ R` is permission together with
  `run = some R`; `Context.PermittedResults` is the set of results of all
  permitted traces.

Consequences proved here: determinism given the trace
(`Context.executes_functional`); key, epoch and length facts of every
permitted result (`Context.executes_checkpoints`); the parameter snapshots
are the interpreted optimizer trajectory of the initial parameters and the
gradients that the network computed (`Context.executes_parameters`); under
the released loader the recorded batch sizes of every epoch sum to the number
of training examples (`Context.executes_examples`); when the choice type has a
single element and the declared loader admits one batch list, the permitted
trace is unique and the execution relation is an exact output function
(`Context.executes_iff_canonical`); for Boolean loaders permission is
computable (`Context.checkPermitted_iff`).

What the interface leaves open: the network semantics is a parameter of the
context. Under `unconstrainedNetwork`, whose choices carry every output, the
execution relation constrains no loss and no prediction (the synthetic
module proves this for every loss and prediction of a two-epoch shape); the
content of a production premise for losses and predictions is exactly the
content of the designated network semantics. No statement asserts that two
runs with equal options give equal results; a rerun is a new observation of
the same network semantics only under its own production premise.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign MatchedLoss

/-! ## Network semantics, contexts and keys -/

/-- The designated network computation of the model files, with parameters
`Fin m → C`, non-parameter state `σ` and explicit random choices `ρ`. It reads
only the network values of the options and the network view of the input: it
cannot depend on the optimizer branch, the learning rate, the weight decay,
the schedule or the run values, and it cannot read the test labels. The
identity string is part of every run key. -/
structure NetworkSemantics (C σ ρ : Type*) (m N n classes : ℕ) where
  identity : String
  /-- Initial parameters and non-parameter state. -/
  initialization : NetworkOptions → Environment C → NetworkInput N n classes → ρ → (Fin m → C) × σ
  /-- One training-mode forward pass with criterion and backward pass: loss,
  gradient and next non-parameter state. -/
  train : NetworkOptions → Environment C → NetworkInput N n classes → (Fin m → C) → σ →
    List (Fin N) → ρ → ℚ × (Fin m → C) × σ
  /-- Evaluation mode: ranked test predictions from the parameters and the
  non-parameter state. -/
  evaluate : NetworkOptions → Environment C → NetworkInput N n classes → (Fin m → C) → σ → ρ →
    RankedPredictions n classes

/-- The designated execution context: program, input, environment, the
network semantics shared by all runs in the context, and the declared
permitted set of delivered batch lists for the options and the epoch. -/
structure Context (C σ ρ : Type*) (m N n classes : ℕ) where
  program : Program
  input : Input N n classes
  environment : Environment C
  network : NetworkSemantics C σ ρ m N n classes
  loader : Options → ℕ → List (List (Fin N)) → Prop

/-- Comparable identity of one run: program, input, environment, network
semantics identity and the full configuration. No free-form name is part of
it. A key identifies designations, not an execution. -/
structure RunKey where
  program : ProgramKey
  input : InputKey
  environment : EnvironmentIdentity
  network : String
  options : Options
  deriving DecidableEq, Repr

variable {C σ ρ : Type*} {m N n classes : ℕ}

def Context.key (ctx : Context C σ ρ m N n classes) (o : Options) : RunKey :=
  ⟨ctx.program.key, ctx.input.key, ctx.environment.identity, ctx.network.identity, o⟩

/-! ## Choices, log and result -/

/-- Realized choices of one epoch: delivered batches, one choice per optimizer
call, and the evaluation choice. -/
structure EpochChoice (ρ : Type*) (N : ℕ) where
  batches : List (List (Fin N))
  calls : List ρ
  evaluation : ρ

/-- A choice trace: the initialization choice and the choices of every epoch. -/
structure ChoiceTrace (ρ : Type*) (N : ℕ) where
  initial : ρ
  epochs : List (EpochChoice ρ N)

/-- One optimizer call as executed: the parameters and non-parameter state
that the network received, the batch, the choice, the loss, the gradient and
the next non-parameter state that it computed, and the rate and current decay
computed by the control. -/
structure CallRecord (C σ ρ : Type*) (m N : ℕ) where
  parameters : Fin m → C
  stateBefore : σ
  batch : List (Fin N)
  choice : ρ
  loss : ℚ
  gradient : Fin m → C
  stateAfter : σ
  rate : C
  decayNow : C

/-- One epoch as executed: its number, delivered batches, call records, the
optimizer state and the non-parameter state after the epoch, the evaluation
choice, and the test predictions computed from that state. -/
structure EpochRecord (C σ ρ : Type*) (m N n classes : ℕ) where
  epoch : ℕ
  batches : List (List (Fin N))
  calls : List (CallRecord C σ ρ m N)
  optimizer : OptimizerState C m
  network : σ
  evaluation : ρ
  predictions : RankedPredictions n classes

/-- State of a run between optimizer calls. -/
structure RunState (C σ : Type*) (m : ℕ) where
  optimizer : OptimizerState C m
  control : ControlState C
  network : σ

section Run

variable (net : NetworkSemantics C σ ρ m N n classes) (E : Environment C) (D : Input N n classes)
  (κ : OptimizerConstants) (o : Options) (callSyntax : ℕ → List Source.Assignment) (size : ℕ)

/-- One optimizer call: the network's training pass on the batch, the control,
then the interpreted optimizer call with the computed gradient. -/
def stepCall (epoch : ℕ) (st : RunState C σ m) (b : List (Fin N)) (r : ρ) :
    CallRecord C σ ρ m N × RunState C σ m :=
  let out := net.train o.network E D.networkView st.optimizer.param st.network b r
  let control := controlCall E o epoch size st.control
  (⟨st.optimizer.param, st.network, b, r, out.1, out.2.1, out.2.2, control.1.1, control.1.2⟩,
    ⟨optimizerCall E κ o callSyntax st.optimizer out.2.1 control.1.1 control.1.2, control.2, out.2.2⟩)

/-- The calls of one epoch, one per delivered batch. -/
def runCalls (epoch : ℕ) : List (List (Fin N)) → List ρ → RunState C σ m →
    List (CallRecord C σ ρ m N) × RunState C σ m
  | b :: bs, r :: rs, st =>
      let first := stepCall net E D κ o callSyntax size epoch st b r
      let rest := runCalls epoch bs rs first.2
      (first.1 :: rest.1, rest.2)
  | _, _, st => ([], st)

/-- The epochs of a run from the given epoch number: the calls, then the
evaluation in evaluation mode at the state after the epoch. -/
def runEpochs : ℕ → List (EpochChoice ρ N) → RunState C σ m → List (EpochRecord C σ ρ m N n classes)
  | _, [], _ => []
  | epoch, e :: es, st =>
      let r := runCalls net E D κ o callSyntax size epoch e.batches e.calls st
      ⟨epoch, e.batches, r.1, r.2.optimizer, r.2.network, e.evaluation,
        net.evaluate o.network E D.networkView r.2.optimizer.param r.2.network e.evaluation⟩ ::
        runEpochs (epoch + 1) es r.2

/-- The interpreted part of one epoch, applied to the given gradients alone. -/
def interpretEpoch (epoch : ℕ) : List (Fin m → C) → OptimizerState C m × ControlState C →
    OptimizerState C m × ControlState C
  | [], st => st
  | u :: us, st =>
      let control := controlCall E o epoch size st.2
      interpretEpoch epoch us (optimizerCall E κ o callSyntax st.1 u control.1.1 control.1.2, control.2)

/-- The interpreted trajectory: the optimizer state after every epoch. -/
def interpretRun : ℕ → List (List (Fin m → C)) → OptimizerState C m × ControlState C →
    List (OptimizerState C m)
  | _, [], _ => []
  | epoch, us :: rest, st =>
      let st' := interpretEpoch E κ o callSyntax size epoch us st
      st'.1 :: interpretRun (epoch + 1) rest st'

end Run

/-- The state before the first call: the initialized parameters with zero
optimizer buffers, the control set by the trainer, and the initialized
non-parameter state. -/
def Context.startState (ctx : Context C σ ρ m N n classes) (o : Options) (r : ρ) : RunState C σ m :=
  ⟨initialState ctx.environment
      (ctx.network.initialization o.network ctx.environment ctx.input.networkView r).1,
    initialControl ctx.environment o,
    (ctx.network.initialization o.network ctx.environment ctx.input.networkView r).2⟩

/-- The log of a run, when the options are in the interpreted domain and the
program interprets the optimizer for them. -/
def Context.runLog (ctx : Context C σ ρ m N n classes) (o : Options) (τ : ChoiceTrace ρ N) :
    Option (List (EpochRecord C σ ρ m N n classes)) :=
  if o.Interpreted then
    (ctx.program.optimizer o).map fun callSyntax =>
      runEpochs ctx.network ctx.environment ctx.input ctx.program.constants o callSyntax
        (trainSize N o.batchSize) o.startEpoch τ.epochs (ctx.startState o τ.initial)
  else none

/-- The result at one checkpoint: epoch number, number of optimizer calls so
far, parameters, non-parameter state, and the consumed observation. -/
structure CheckpointResult (C σ : Type*) (m n classes : ℕ) where
  epoch : ℕ
  updates : ℕ
  parameters : Fin m → C
  network : σ
  observation : CheckpointObservation n classes

/-- The batch size and exact loss of a call, as the existing `BatchLoss`. -/
def CallRecord.batchLoss (r : CallRecord C σ ρ m N) : BatchLoss := ⟨r.batch.length, r.loss⟩

def EpochRecord.result (r : EpochRecord C σ ρ m N n classes) : CheckpointResult C σ m n classes :=
  ⟨r.epoch, r.optimizer.calls, r.optimizer.param, r.network,
    ⟨r.calls.map CallRecord.batchLoss, r.predictions⟩⟩

/-- The result of a run: its key and one checkpoint result per epoch. -/
structure RunResult (C σ : Type*) (m n classes : ℕ) where
  key : RunKey
  checkpoints : List (CheckpointResult C σ m n classes)

def Context.run (ctx : Context C σ ρ m N n classes) (o : Options) (τ : ChoiceTrace ρ N) :
    Option (RunResult C σ m n classes) :=
  (ctx.runLog o τ).map fun log => ⟨ctx.key o, log.map EpochRecord.result⟩

/-! ## Permission and execution -/

/-- The realized choices are permitted: one epoch choice per configured epoch,
one call choice per delivered batch, and every delivered batch list of the
log in the declared permitted set. Every choice of type `ρ` is permitted. -/
def Context.Permitted (ctx : Context C σ ρ m N n classes) (o : Options) (τ : ChoiceTrace ρ N) :
    Prop :=
  τ.epochs.length = o.epochCount ∧ (∀ e ∈ τ.epochs, e.calls.length = e.batches.length) ∧
    ∃ log, ctx.runLog o τ = some log ∧ ∀ r ∈ log, ctx.loader o r.epoch r.batches

/-- Execution relation: the trace is permitted and the run yields `R`. -/
def Context.Executes (ctx : Context C σ ρ m N n classes) (o : Options) (τ : ChoiceTrace ρ N)
    (R : RunResult C σ m n classes) : Prop :=
  ctx.Permitted o τ ∧ ctx.run o τ = some R

/-- Results of all permitted traces. -/
def Context.PermittedResults (ctx : Context C σ ρ m N n classes) (o : Options) :
    Set (RunResult C σ m n classes) :=
  {R | ∃ τ, ctx.Executes o τ R}

/-! ## Consequences -/

section Lemmas

variable (net : NetworkSemantics C σ ρ m N n classes) (E : Environment C) (D : Input N n classes)
  (κ : OptimizerConstants) (o : Options) (callSyntax : ℕ → List Source.Assignment) (size : ℕ)

theorem runEpochs_length : ∀ (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m),
    (runEpochs net E D κ o callSyntax size epoch es st).length = es.length
  | _, [], _ => rfl
  | epoch, _ :: es, _ => by
      simp only [runEpochs, List.length_cons, runEpochs_length (epoch + 1) es]

theorem runEpochs_epoch : ∀ (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m),
    (runEpochs net E D κ o callSyntax size epoch es st).map EpochRecord.epoch =
      List.range' epoch es.length
  | _, [], _ => rfl
  | epoch, _ :: es, _ => by
      simp only [runEpochs, List.map_cons, List.length_cons, List.range'_succ,
        runEpochs_epoch (epoch + 1) es]

theorem runEpochs_batches : ∀ (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m),
    (runEpochs net E D κ o callSyntax size epoch es st).map EpochRecord.batches =
      es.map EpochChoice.batches
  | _, [], _ => rfl
  | epoch, _ :: es, _ => by
      simp only [runEpochs, List.map_cons, runEpochs_batches (epoch + 1) es]

theorem runCalls_batches (epoch : ℕ) : ∀ (bs : List (List (Fin N))) (rs : List ρ)
    (st : RunState C σ m), rs.length = bs.length →
    (runCalls net E D κ o callSyntax size epoch bs rs st).1.map CallRecord.batch = bs
  | [], [], _, _ => rfl
  | _ :: bs, _ :: rs, _, h => by
      simp only [runCalls, List.map_cons, stepCall]
      rw [runCalls_batches epoch bs rs _ (by simpa using h)]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h

/-- The optimizer and control part of the state after the calls of an epoch is
the interpreted part applied to the gradients that the network computed. -/
theorem runCalls_optimizer (epoch : ℕ) : ∀ (bs : List (List (Fin N))) (rs : List ρ)
    (st : RunState C σ m),
    ((runCalls net E D κ o callSyntax size epoch bs rs st).2.optimizer,
      (runCalls net E D κ o callSyntax size epoch bs rs st).2.control) =
      interpretEpoch E κ o callSyntax size epoch
        ((runCalls net E D κ o callSyntax size epoch bs rs st).1.map CallRecord.gradient)
        (st.optimizer, st.control)
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | _ :: bs, _ :: rs, _ => by
      simp only [runCalls, List.map_cons, interpretEpoch, stepCall]
      exact runCalls_optimizer epoch bs rs _

theorem runEpochs_optimizer : ∀ (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m),
    (runEpochs net E D κ o callSyntax size epoch es st).map EpochRecord.optimizer =
      interpretRun E κ o callSyntax size epoch
        ((runEpochs net E D κ o callSyntax size epoch es st).map fun r =>
          r.calls.map CallRecord.gradient)
        (st.optimizer, st.control)
  | _, [], _ => rfl
  | epoch, e :: es, st => by
      have h := runCalls_optimizer net E D κ o callSyntax size epoch e.batches e.calls st
      simp only [runEpochs, List.map_cons, interpretRun]
      rw [← h, runEpochs_optimizer (epoch + 1) es _]

theorem runEpochs_mem (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m)
    (h : ∀ e ∈ es, e.calls.length = e.batches.length) :
    ∀ r ∈ runEpochs net E D κ o callSyntax size epoch es st, r.calls.map CallRecord.batch = r.batches := by
  induction es generalizing epoch st with
  | nil => simp [runEpochs]
  | cons e es ih =>
      intro r hr
      simp only [runEpochs, List.mem_cons] at hr
      rcases hr with rfl | hr
      · exact runCalls_batches net E D κ o callSyntax size epoch e.batches e.calls st
          (h e List.mem_cons_self)
      · exact ih (epoch + 1) _ (fun x hx => h x (List.mem_cons_of_mem e hx)) r hr

/-- The run depends on the options only through their network values, the
trainer control and the optimizer call: two option values with the same
network projection, the same control and the same optimizer call give the same
log. In particular the network functions of the runs of a comparison, whose
options share the network values, are the same, and those runs differ only
through `controlCall` and `optimizerCall`. -/
theorem stepCall_options {o o' : Options} (hn : o.network = o'.network)
    (hc : controlCall E o = controlCall E o') (ho : optimizerCall (m := m) E κ o = optimizerCall (m := m) E κ o') :
    stepCall net E D κ o callSyntax size = stepCall net E D κ o' callSyntax size := by
  funext epoch st b r
  simp only [stepCall]
  rw [hn, hc, ho]

theorem runCalls_options {o o' : Options} (hn : o.network = o'.network)
    (hc : controlCall E o = controlCall E o') (ho : optimizerCall (m := m) E κ o = optimizerCall (m := m) E κ o')
    (epoch : ℕ) : ∀ (bs : List (List (Fin N))) (rs : List ρ) (st : RunState C σ m),
    runCalls net E D κ o callSyntax size epoch bs rs st =
      runCalls net E D κ o' callSyntax size epoch bs rs st
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | b :: bs, r :: rs, st => by
      have hs := stepCall_options net E D κ callSyntax size hn hc ho
      simp only [runCalls]
      rw [hs, runCalls_options hn hc ho epoch bs rs _]

theorem runEpochs_options {o o' : Options} (hn : o.network = o'.network)
    (hc : controlCall E o = controlCall E o') (ho : optimizerCall (m := m) E κ o = optimizerCall (m := m) E κ o') :
    ∀ (epoch : ℕ) (es : List (EpochChoice ρ N)) (st : RunState C σ m),
    runEpochs net E D κ o callSyntax size epoch es st =
      runEpochs net E D κ o' callSyntax size epoch es st
  | _, [], _ => rfl
  | epoch, e :: es, st => by
      have hr := runCalls_options net E D κ callSyntax size hn hc ho epoch e.batches e.calls st
      simp only [runEpochs]
      rw [hr, hn, runEpochs_options hn hc ho (epoch + 1) es _]

end Lemmas

/-- Two option values with the same network projection give the same network
functions: a network semantics cannot distinguish the optimizer branch, the
learning rate, the weight decay, the schedule or the run values. -/
theorem NetworkSemantics.functions_eq (net : NetworkSemantics C σ ρ m N n classes)
    {o o' : Options} (h : o.network = o'.network) (E : Environment C) (D : Input N n classes) :
    net.initialization o.network E D.networkView = net.initialization o'.network E D.networkView ∧
      net.train o.network E D.networkView = net.train o'.network E D.networkView ∧
      net.evaluate o.network E D.networkView = net.evaluate o'.network E D.networkView := by
  rw [h]
  exact ⟨rfl, rfl, rfl⟩

/-- The network functions do not depend on the test labels of the input. -/
theorem NetworkSemantics.labels_eq (net : NetworkSemantics C σ ρ m N n classes) (o : Options)
    (E : Environment C) (D : Input N n classes) (target : Fin n → Fin classes) :
    net.evaluate o.network E
        ({ D with evaluation := { D.evaluation with target := target } } : Input N n classes).networkView =
      net.evaluate o.network E D.networkView ∧
    net.train o.network E
        ({ D with evaluation := { D.evaluation with target := target } } : Input N n classes).networkView =
      net.train o.network E D.networkView := by
  rw [Input.networkView_target]
  exact ⟨rfl, rfl⟩

variable {ctx : Context C σ ρ m N n classes} {o : Options} {τ : ChoiceTrace ρ N}
  {R R' : RunResult C σ m n classes}

/-- Determinism given the trace. -/
theorem Context.executes_functional (h : ctx.Executes o τ R) (h' : ctx.Executes o τ R') : R = R' :=
  Option.some.inj (h.2.symm.trans h'.2)

theorem Context.runLog_eq (hi : o.Interpreted) {callSyntax : ℕ → List Source.Assignment}
    (hs : ctx.program.optimizer o = some callSyntax) :
    ctx.runLog o τ = some (runEpochs ctx.network ctx.environment ctx.input ctx.program.constants o
      callSyntax (trainSize N o.batchSize) o.startEpoch τ.epochs (ctx.startState o τ.initial)) := by
  unfold Context.runLog
  split
  · simp only [hs, Option.map_some]
  · contradiction

theorem Context.run_eq_some (h : ctx.run o τ = some R) :
    o.Interpreted ∧ ∃ callSyntax, ctx.program.optimizer o = some callSyntax ∧
      R = ⟨ctx.key o, (runEpochs ctx.network ctx.environment ctx.input ctx.program.constants o
        callSyntax (trainSize N o.batchSize) o.startEpoch τ.epochs
        (ctx.startState o τ.initial)).map EpochRecord.result⟩ := by
  unfold Context.run Context.runLog at h
  split at h
  · rename_i hi
    simp only [Option.map_map, Option.map_eq_some_iff, Function.comp_apply] at h
    obtain ⟨callSyntax, hs, rfl⟩ := h
    exact ⟨hi, callSyntax, hs, rfl⟩
  · simp at h

/-- Every permitted result carries the key of its own context and options, one
checkpoint per configured epoch, and the epoch numbers `startEpoch`,
`startEpoch + 1`, and so on. -/
theorem Context.executes_checkpoints (h : ctx.Executes o τ R) :
    R.key = ctx.key o ∧ R.checkpoints.length = o.epochCount ∧
      R.checkpoints.map CheckpointResult.epoch = List.range' o.startEpoch o.epochCount := by
  obtain ⟨⟨hlen, _, _⟩, hrun⟩ := h
  obtain ⟨_, callSyntax, _, rfl⟩ := Context.run_eq_some hrun
  refine ⟨rfl, ?_, ?_⟩
  · simp only [List.length_map, runEpochs_length, hlen]
  · rw [List.map_map]
    have he := runEpochs_epoch ctx.network ctx.environment ctx.input ctx.program.constants o callSyntax
      (trainSize N o.batchSize) o.startEpoch τ.epochs (ctx.startState o τ.initial)
    rw [← hlen, ← he]
    rfl

/-- The parameter snapshots of an execution are the interpreted optimizer
trajectory of the initialized parameters and the gradients that the network
computed, as recorded in the log. -/
theorem Context.executes_parameters (h : ctx.Executes o τ R) :
    ∃ callSyntax log, ctx.program.optimizer o = some callSyntax ∧ ctx.runLog o τ = some log ∧
      R.checkpoints.map CheckpointResult.parameters =
        (interpretRun ctx.environment ctx.program.constants o callSyntax (trainSize N o.batchSize)
          o.startEpoch (log.map fun r => r.calls.map CallRecord.gradient)
          ((ctx.startState o τ.initial).optimizer, (ctx.startState o τ.initial).control)).map
            OptimizerState.param := by
  obtain ⟨-, hrun⟩ := h
  obtain ⟨hi, callSyntax, hs, rfl⟩ := Context.run_eq_some hrun
  refine ⟨callSyntax, _, hs, Context.runLog_eq hi hs, ?_⟩
  rw [← runEpochs_optimizer, List.map_map, List.map_map]
  rfl

/-! ## The released loader -/

/-- Consecutive chunks of at most `size` elements, at most `fuel` of them. -/
def chunksFuel {β : Type*} (size : ℕ) : ℕ → List β → List (List β)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, x :: xs => (x :: xs).take size :: chunksFuel size fuel ((x :: xs).drop size)

/-- Consecutive chunks of `size` elements, the last possibly shorter: the
batches `perm:narrow(1, idx, math.min(batchSize, size - idx + 1))` of
dataloader.lua. -/
def chunks {β : Type*} (size : ℕ) (l : List β) : List (List β) := chunksFuel size l.length l

theorem chunksFuel_flatten {β : Type*} (size : ℕ) (hs : 0 < size) :
    ∀ (fuel : ℕ) (l : List β), l.length ≤ fuel → (chunksFuel size fuel l).flatten = l
  | 0, l, h => by
      have : l = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
      subst this
      rfl
  | _ + 1, [], _ => rfl
  | fuel + 1, x :: xs, h => by
      simp only [chunksFuel, List.flatten_cons]
      rw [chunksFuel_flatten size hs fuel _ (by simp only [List.length_drop, List.length_cons] at h ⊢; omega)]
      exact List.take_append_drop size (x :: xs)

theorem chunks_flatten {β : Type*} (size : ℕ) (hs : 0 < size) (l : List β) :
    (chunks size l).flatten = l :=
  chunksFuel_flatten size hs l.length l le_rfl

/-- The released loader: a positive batch size, and the delivered batches are,
in some order, the consecutive chunks of some ordering of all training
examples. The ordering is drawn by `torch.randperm`; the delivery order is
that of worker-thread completion. Neither is fixed here. -/
def releasedLoader (N : ℕ) (o : Options) (_epoch : ℕ) (delivered : List (List (Fin N))) : Prop :=
  0 < o.batchSize ∧ ∃ order : List (Fin N), order.Perm (List.finRange N) ∧
    delivered.Perm (chunks o.batchSize order)

/-- Under the released loader the delivered batch sizes sum to the number of
training examples. -/
theorem releasedLoader_examples {o : Options} {epoch : ℕ} {delivered : List (List (Fin N))}
    (h : releasedLoader N o epoch delivered) : (delivered.map List.length).sum = N := by
  obtain ⟨hs, order, hperm, hdel⟩ := h
  rw [← List.length_flatten, hdel.flatten.length_eq, chunks_flatten _ hs, hperm.length_eq,
    List.length_finRange]

/-- The context of the released program on an input, in an environment, with a
designated network semantics: the released loader is the declared permitted
set of delivered batch lists. -/
def releasedContext (D : Input N n classes) (E : Environment C)
    (net : NetworkSemantics C σ ρ m N n classes) : Context C σ ρ m N n classes :=
  ⟨releasedProgram, D, E, net, releasedLoader N⟩

/-- The network semantics whose choices carry every output: the initial
parameters, the loss and gradient of every call, and the predictions of every
evaluation; there is no non-parameter state. A production premise under it
constrains no loss and no prediction. -/
def unconstrainedNetwork (C : Type*) (m N n classes : ℕ) :
    NetworkSemantics C Unit ((Fin m → C) × ℚ × (Fin m → C) × RankedPredictions n classes)
      m N n classes where
  identity := "unconstrained: every output is a choice"
  initialization _ _ _ r := (r.1, ())
  train _ _ _ _ _ _ r := (r.2.1, r.2.2.1, ())
  evaluate _ _ _ _ _ r := r.2.2.2

theorem totalExamples_map_batchLoss (l : List (CallRecord C σ ρ m N)) :
    totalExamples (l.map CallRecord.batchLoss) = ((l.map CallRecord.batch).map List.length).sum := by
  induction l with
  | nil => rfl
  | cons r l ih => simp [totalExamples, CallRecord.batchLoss, ih]

/-- Under the released loader, at every checkpoint of every execution the
recorded batch sizes sum to the number of training examples, whatever the
realized ordering and delivery order. -/
theorem Context.executes_examples
    (hl : ∀ o e bs, ctx.loader o e bs → releasedLoader N o e bs)
    (h : ctx.Executes o τ R) : ∀ c ∈ R.checkpoints, totalExamples c.observation.batches = N := by
  obtain ⟨⟨_, hcalls, log, hlog, hperm⟩, hrun⟩ := h
  obtain ⟨hi, callSyntax, hs, rfl⟩ := Context.run_eq_some hrun
  rw [Context.runLog_eq hi hs, Option.some.injEq] at hlog
  intro c hc
  simp only [List.mem_map] at hc
  obtain ⟨r, hr, rfl⟩ := hc
  have hb := runEpochs_mem _ _ _ _ _ _ _ _ _ _ hcalls r hr
  have hp := hperm r (hlog ▸ hr)
  simp only [EpochRecord.result]
  rw [totalExamples_map_batchLoss, hb]
  exact releasedLoader_examples (hl _ _ _ hp)

/-! ## A unique permitted trace -/

/-- The trace whose every choice is `default` and whose delivered batch list
is `batches` in each of `count` epochs. -/
def canonicalTrace [Inhabited ρ] (batches : List (List (Fin N))) (count : ℕ) : ChoiceTrace ρ N :=
  ⟨default, List.replicate count ⟨batches, List.replicate batches.length default, default⟩⟩

/-- When the choice type has a single element and the declared loader admits
exactly the batch list `L o`, the only permitted trace is the canonical one:
the execution relation is the exact output function of the context. -/
theorem Context.executes_iff_canonical [Unique ρ] {L : Options → List (List (Fin N))}
    (hL : ∀ o e bs, ctx.loader o e bs ↔ bs = L o) :
    ctx.Executes o τ R ↔
      τ = canonicalTrace (L o) o.epochCount ∧ ctx.run o (canonicalTrace (L o) o.epochCount) = some R := by
  constructor
  · rintro ⟨⟨hlen, hcalls, log, hlog, hperm⟩, hrun⟩
    have hτ : τ = canonicalTrace (L o) o.epochCount := by
      obtain ⟨hi, callSyntax, hs, -⟩ := Context.run_eq_some hrun
      rw [Context.runLog_eq hi hs, Option.some.injEq] at hlog
      have hb : ∀ e ∈ τ.epochs, e.batches = L o := by
        intro e he
        have hmem : e.batches ∈ log.map EpochRecord.batches := by
          rw [← hlog, runEpochs_batches]
          exact List.mem_map_of_mem he
        obtain ⟨r, hr, hre⟩ := List.mem_map.mp hmem
        rw [← hre]
        exact (hL _ _ _).mp (hperm r hr)
      obtain ⟨init, es⟩ := τ
      simp only at hlen hcalls hb
      have hes : es = List.replicate o.epochCount
          ⟨L o, List.replicate (L o).length default, default⟩ := by
        rw [List.eq_replicate_iff]
        refine ⟨hlen, fun e he => ?_⟩
        obtain ⟨bs, cs, ev⟩ := e
        have h1 : bs = L o := hb _ he
        have h2 : cs.length = bs.length := hcalls _ he
        subst h1
        have h3 : cs = List.replicate (L o).length default := by
          rw [List.eq_replicate_iff]
          exact ⟨h2, fun x _ => Subsingleton.elim x default⟩
        rw [h3, Subsingleton.elim ev default]
      rw [hes, Subsingleton.elim init default]
      rfl
    exact ⟨hτ, hτ ▸ hrun⟩
  · rintro ⟨rfl, hrun⟩
    refine ⟨⟨?_, ?_, ?_⟩, hrun⟩
    · simp [canonicalTrace]
    · intro e he
      simp only [canonicalTrace, List.mem_replicate] at he
      rw [he.2]
      simp
    · obtain ⟨hi, callSyntax, hs, -⟩ := Context.run_eq_some hrun
      refine ⟨_, Context.runLog_eq hi hs, fun r hr => (hL _ _ _).mpr ?_⟩
      have hmem := List.mem_map_of_mem (f := EpochRecord.batches) hr
      rw [runEpochs_batches] at hmem
      simp only [canonicalTrace, List.map_replicate, List.mem_replicate] at hmem
      exact hmem.2

/-! ## Boolean loaders -/

/-- Boolean form of `Context.Permitted` for a loader given by a Boolean check. -/
def Context.checkPermitted (ctx : Context C σ ρ m N n classes)
    (check : Options → ℕ → List (List (Fin N)) → Bool) (o : Options) (τ : ChoiceTrace ρ N) : Bool :=
  decide (τ.epochs.length = o.epochCount) &&
    τ.epochs.all (fun e => decide (e.calls.length = e.batches.length)) &&
    match ctx.runLog o τ with
    | some log => log.all fun r => check o r.epoch r.batches
    | none => false

theorem Context.checkPermitted_iff (check : Options → ℕ → List (List (Fin N)) → Bool)
    (hc : ∀ o e bs, ctx.loader o e bs ↔ check o e bs = true) :
    ctx.checkPermitted check o τ = true ↔ ctx.Permitted o τ := by
  unfold Context.checkPermitted Context.Permitted
  cases hl : ctx.runLog o τ with
  | none => simp
  | some log =>
      simp [hc, List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

end AdamW.Execution
