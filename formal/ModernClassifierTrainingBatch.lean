import ModernClassifierObservedOptimizer

/-!
One designated classifier training batch as an actual `IO` action: the objective and observer
action `ModernClassifierObservers.observeClassifier`, then the observed optimizer operation of
`ModernClassifierObservedOptimizer` on the record that action returned.

**Generic helper.** `composeBatch observe optimize` runs the `IO` action `observe`, which returns an
objective failure or a record, and passes its result to the pure phase `afterObserve optimize`:

- `.error failure` becomes `.error (.objective failure)`, with the same failure;
- `.ok observed` is passed to `optimize` (`optimizePhase`). An optimizer `.error message` becomes
  `.error (.optimizer message)`, with the same message. An optimizer `.ok output` becomes `.ok` of
  the record `BatchResult` holding `observed`, `output` and the equation
  `optimized : optimize observed = .ok output`, filled from the optimizer's own result.

Nothing is caught. An `IO` error of `observe` is the batch's error, with the same world-token
result, and the second phase throws nothing (`composeBatch_error_iff`). The possible returns of the
batch are exactly `afterObserve optimize` of the possible returns of `observe`
(`composeBatch_canReturn`).

**Classifier batches.** `classifierBatch B hB cfg sel env state images labels optimize` is
`composeBatch (observeClassifier B hB cfg sel env state images labels) optimize`. The four
designated batches take the pre-forward `state`, the `images`, the `labels`, the block selection
`sel`, the environment `env`, the method's coefficients and the supplied optimizer `states`. They
pass the successful record to the corresponding observed operation:

- `adamBatch … lam states`: `observedAdam lam observed states`;
- `adamWBatch … states`: `observedAdamW observed states`;
- `sgdBatch … α lam η states`: `observedSGD α lam η observed states`;
- `sgdwBatch … α lam η states`: `observedSGDW α lam η observed states`.

No post-observer pack and no direction pack is accepted. The optimizer reads the record's own
`run.after` and its own objective's directions.

**Returned values.** A successful batch is a `BatchResult` with three fields. `observed` is the
`ClassifierObserved` record. It carries the objective, its success equation, the observer run and
the run's possible-return relation. `output` is the optimizer output, and `optimized` is the
optimizer's equation. The next batch and a measurement read `BatchResult.tensors` (the next
parameter and buffer tensors), `BatchResult.optimizerStates` and `BatchResult.loss`, the same
objective's loss. The supplied optimizer states stay explicit arguments; nothing here establishes
their initialization or history.

**Error behavior.**
- An objective failure is returned as `.error (.objective failure)` before any observer runs
  (`classifierBatch_objective_error`), and a possible return `.error (.objective failure)` arises
  only from `lossAndDirections … = .error failure` (`classifierBatch_returned_objective`).
- When the objective succeeds and the actual observer action `classifierObservers objective`
  throws `e` from world token `s`, the batch throws `e` with the same result
  (`classifierBatch_observer_error`, through the pinned `attach`: `io_attach_error`). In general
  the batch throws exactly when `observeClassifier` throws (`classifierBatch_error_iff`).
- An optimizer failure would be returned as `.error (.optimizer message)`. For the four designated
  operations no possible return has that form (`adamBatch_no_optimizer_error`, …), by the accepted
  success equations `observedAdam_eq`, ….

**Proved here.** For every possible successful return `.ok batch` of a designated batch
(`adamBatch_returned`, …):
- `batch.observed` is a possible successful return of the same `observeClassifier` call;
- `BatchOutcome` holds (`classifierBatch_outcome`), from the accepted theorems:
  - the output is the flag-gated traversal over the record's `run.after` and its objective's
    `reverseDirections`;
  - at a trainable position, the output tensor and optimizer state are the method's own step on
    the pre-forward `state` tensor and that position's reverse direction; at every other position,
    the tensor returned by the actual observer action and the supplied optimizer state
    (`PositionalUpdate`);
  - the record's whole-action possible-return relation and its `ReturnedRun` unrolling are kept
    (`ObservedProvenance`);
  - the returned loss is the loss entry of the pure evaluation of the same built graph on the
    supplied inputs, and the reverse directions used by the optimizer are the leading state block
    of the dense reverse of that graph seeded at the same loss index
    (`ModernClassifierObjective.lossAndDirections_success`).

**Scope.** This is part of the designated immutable application: one batch, not a trainer. No
schedule, network or optimizer-state initialization, randomness or selector history, state
transport between batch sizes or epoch is constructed or assumed, and no equality with the
library's mutable alias-aware trainer, native, GPU or PyTorch execution, or the exact-real
recurrences is asserted. `MonadAttach.CanReturn` is a logical possible return of the Lean
definitions. It is not a realized execution, not uniqueness, and not success from every world token
or on other inputs. The objective's directions are not recomputed for the updated state.
-/

namespace ModernClassifierTrainingBatch

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObjective (ObjectiveFailure)
open ModernClassifierObservers
open ModernClassifierOptimizer
open ModernClassifierObservedOptimizer

/-! ### Pinned `IO` steps

The pinned `IO` is `EST IO.Error IO.RealWorld` (`Init/System/IO.lean:62,140`), a function from a
world token to `EST.Out.ok a s'` or `EST.Out.error e s'`; its bind and `attach` are the `EST` ones
(`Init/System/ST.lean:85-88,119-123`). These lemmas unfold those definitions. -/

/-- A bind whose first action returns `.ok a` from world token `s` continues with `f a`. -/
theorem io_bind_ok {α β : Type} {x : IO α} {f : α → IO β} {s s₁ : Void IO.RealWorld} {a : α}
    (hx : x s = EST.Out.ok a s₁) : (x >>= f) s = f a s₁ := by
  change EST.bind x f s = f a s₁
  first
    | simp only [EST.bind, hx]
    | (unfold EST.bind; simp only [hx])

/-- A bind whose first action throws from world token `s` throws the same error, with the same
world-token result. -/
theorem io_bind_error {α β : Type} {x : IO α} {f : α → IO β} {s s₁ : Void IO.RealWorld}
    {e : IO.Error} (hx : x s = EST.Out.error e s₁) : (x >>= f) s = EST.Out.error e s₁ := by
  change EST.bind x f s = EST.Out.error e s₁
  first
    | simp only [EST.bind, hx]
    | (unfold EST.bind; simp only [hx])

/-- The pinned `attach` passes a thrown error through unchanged, with the same world-token result.

In the pinned Lean 4.34.0-rc1, the `IO` instance is
`inferInstanceAs (MonadAttach (EST ε IO.RealWorld))` (`Init/System/IO.lean:99`). `inferInstanceAs`
wraps its `attach` field in the semireducible auxiliary definition `instMonadAttachEIO._aux_3`
(`Lean/Meta/WrapInstance.lean`), whose value is the `EST` field
`fun x s => match h : x s with | .ok a s' => .ok ⟨a, s, s', h⟩ s' | .error e s' => .error e s'`
(`Init/System/ST.lean:119-123`). Weak-head normalization at default transparency unfolds the
projection, the instance and `_aux_3`, and stops at that `match`, whose discriminant `x s` is stuck
(matchers are not delta-unfolded, `Lean/Meta/WHNF.lean:907-909`). `split` then cases on `x s`; in
the error case the error and the token are extracted with `injection` before the goal, at the
`attach` result type, is rewritten. The second alternative reaches the same `match` by unfolding
`instMonadAttachEIO` and `instMonadAttachEIO._aux_3`. -/
theorem io_attach_error {α : Type} {x : IO α} {s s₁ : Void IO.RealWorld} {e : IO.Error}
    (hx : x s = EST.Out.error e s₁) : MonadAttach.attach x s = EST.Out.error e s₁ := by
  first
    | conv =>
        lhs
        whnf
      split
      next a s₂ h =>
        have impossible := hx.symm.trans h
        cases impossible
      next e₂ s₂ h =>
        have same := hx.symm.trans h
        injection same with herror htoken
        rw [herror, htoken]
        rfl
    | simp only [MonadAttach.attach, instMonadAttachEIO, instMonadAttachEIO._aux_3]
      split
      next a s₂ h =>
        have impossible := hx.symm.trans h
        cases impossible
      next e₂ s₂ h =>
        have same := hx.symm.trans h
        injection same with herror htoken
        rw [herror, htoken]
        rfl

/-! ### The generic composition -/

/-- A failure of one batch, by phase, with the original value. -/
inductive BatchFailure where
  /-- The objective computation failed: its failure, unchanged. -/
  | objective (failure : ObjectiveFailure)
  /-- The optimizer application failed: its message, unchanged. -/
  | optimizer (message : String)
  deriving DecidableEq, Repr

/-- A successful batch: the record returned by the observe phase, the optimizer's output on that
record, and the optimizer's own equation. No field states a positional or provenance conclusion;
those are derived (`classifierBatch_outcome`). -/
structure BatchResult {Observed Output : Type} (optimize : Observed → Except String Output) where
  /-- The record returned by the observe phase. -/
  observed : Observed
  /-- The optimizer's output on `observed`. -/
  output : Output
  /-- `output` is the optimizer's result on `observed`. -/
  optimized : optimize observed = .ok output

/-- The optimizer phase on one record: an optimizer error is kept as `.optimizer`; a success is
recorded with its equation. -/
def optimizePhase {Observed Output : Type} (optimize : Observed → Except String Output)
    (observed : Observed) : Except BatchFailure (BatchResult optimize) :=
  match h : optimize observed with
  | .error message => .error (.optimizer message)
  | .ok output => .ok { observed := observed, output := output, optimized := h }

/-- The pure phase after the observe phase: an objective failure is kept as `.objective`; a record
goes to the optimizer phase. -/
def afterObserve {Observed Output : Type} (optimize : Observed → Except String Output)
    (value : Except ObjectiveFailure Observed) : Except BatchFailure (BatchResult optimize) :=
  match value with
  | .error failure => .error (.objective failure)
  | .ok observed => optimizePhase optimize observed

/-- One batch: the `IO` action `observe`, then the pure phase `afterObserve optimize` on its
result. -/
def composeBatch {Observed Output : Type} (observe : IO (Except ObjectiveFailure Observed))
    (optimize : Observed → Except String Output) :
    IO (Except BatchFailure (BatchResult optimize)) :=
  observe >>= fun value => pure (afterObserve optimize value)

theorem optimizePhase_of_ok {Observed Output : Type} (optimize : Observed → Except String Output)
    (observed : Observed) (output : Output) (h : optimize observed = .ok output) :
    optimizePhase optimize observed =
      .ok { observed := observed, output := output, optimized := h } := by
  unfold optimizePhase
  split
  next message h' =>
    have impossible := h'.symm.trans h
    cases impossible
  next output' h' =>
    have same : output' = output := Except.ok.inj (h'.symm.trans h)
    subst same
    rfl

theorem optimizePhase_of_error {Observed Output : Type}
    (optimize : Observed → Except String Output) (observed : Observed) (message : String)
    (h : optimize observed = .error message) :
    optimizePhase optimize observed = .error (.optimizer message) := by
  unfold optimizePhase
  split
  next message' h' =>
    have same : message' = message := Except.error.inj (h'.symm.trans h)
    subst same
    rfl
  next output h' =>
    have impossible := h'.symm.trans h
    cases impossible

theorem afterObserve_error {Observed Output : Type} (optimize : Observed → Except String Output)
    (failure : ObjectiveFailure) :
    afterObserve optimize (.error failure) = .error (.objective failure) :=
  rfl

theorem afterObserve_ok {Observed Output : Type} (optimize : Observed → Except String Output)
    (observed : Observed) :
    afterObserve optimize (.ok observed) = optimizePhase optimize observed :=
  rfl

/-- From a world token where `observe` returns `value`, the batch returns `afterObserve` of it. -/
theorem composeBatch_ok_world {Observed Output : Type}
    {observe : IO (Except ObjectiveFailure Observed)} {optimize : Observed → Except String Output}
    {s s₁ : Void IO.RealWorld} {value : Except ObjectiveFailure Observed}
    (hx : observe s = EST.Out.ok value s₁) :
    composeBatch observe optimize s = EST.Out.ok (afterObserve optimize value) s₁ := by
  unfold composeBatch
  exact io_bind_ok hx

/-- From a world token where `observe` throws, the batch throws the same error. -/
theorem composeBatch_error_world {Observed Output : Type}
    {observe : IO (Except ObjectiveFailure Observed)} {optimize : Observed → Except String Output}
    {s s₁ : Void IO.RealWorld} {e : IO.Error} (hx : observe s = EST.Out.error e s₁) :
    composeBatch observe optimize s = EST.Out.error e s₁ := by
  unfold composeBatch
  exact io_bind_error hx

/-- The batch throws exactly when `observe` throws, with the same error and world-token result:
the optimizer phase throws nothing and catches nothing. -/
theorem composeBatch_error_iff {Observed Output : Type}
    (observe : IO (Except ObjectiveFailure Observed)) (optimize : Observed → Except String Output)
    (s s₁ : Void IO.RealWorld) (e : IO.Error) :
    composeBatch observe optimize s = EST.Out.error e s₁ ↔ observe s = EST.Out.error e s₁ := by
  constructor
  · intro failed
    cases hx : observe s with
    | ok value s₂ =>
        have impossible := (composeBatch_ok_world (optimize := optimize) hx).symm.trans failed
        cases impossible
    | error e₂ s₂ =>
        -- `same` is an equation at the batch result type; extract the error and the token, then
        -- rewrite the goal, which is at the observe result type.
        have same := (composeBatch_error_world (optimize := optimize) hx).symm.trans failed
        injection same with herror htoken
        rw [herror, htoken]
  · intro failed
    exact composeBatch_error_world failed

/-- The possible returns of the batch are exactly `afterObserve optimize` of the possible returns
of `observe`. -/
theorem composeBatch_canReturn {Observed Output : Type}
    (observe : IO (Except ObjectiveFailure Observed)) (optimize : Observed → Except String Output)
    (result : Except BatchFailure (BatchResult optimize)) :
    MonadAttach.CanReturn (composeBatch observe optimize) result ↔
      ∃ value, MonadAttach.CanReturn observe value ∧ result = afterObserve optimize value := by
  constructor
  · intro returned
    have unfolded : MonadAttach.CanReturn
        (observe >>= fun value => pure (afterObserve optimize value)) result := returned
    obtain ⟨value, hobserve, hpure⟩ := canReturn_io_bind unfolded
    exact ⟨value, hobserve, canReturn_io_pure hpure⟩
  · rintro ⟨value, ⟨s, s₁, hx⟩, rfl⟩
    exact ⟨s, s₁, composeBatch_ok_world hx⟩

/-- A possible successful return of the batch holds a record that `observe` can return. -/
theorem composeBatch_returned_ok {Observed Output : Type}
    (observe : IO (Except ObjectiveFailure Observed)) (optimize : Observed → Except String Output)
    (batch : BatchResult optimize)
    (returned : MonadAttach.CanReturn (composeBatch observe optimize) (.ok batch)) :
    MonadAttach.CanReturn observe (.ok batch.observed) := by
  obtain ⟨value, hobserve, hresult⟩ := (composeBatch_canReturn observe optimize _).1 returned
  cases value with
  | error failure =>
      have impossible := hresult.trans (afterObserve_error optimize failure)
      cases impossible
  | ok observed =>
      cases hopt : optimize observed with
      | error message =>
          have impossible := hresult.trans ((afterObserve_ok optimize observed).trans
            (optimizePhase_of_error optimize observed message hopt))
          cases impossible
      | ok output =>
          have same := Except.ok.inj (hresult.trans ((afterObserve_ok optimize observed).trans
            (optimizePhase_of_ok optimize observed output hopt)))
          subst same
          exact hobserve

/-! ### The classifier batch actions -/

section Actions

variable {Δ : Type} (B : Nat) (hB : 0 < B) (cfg : ModernShakeClassifier.ClassifierConfig)
  (sel : ModernShakeClassifier.BlockSelection Binary32 Δ B) (env : Δ)
  (state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
  (images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B))
  (labels : Fin B → Fin 10)

/-- One classifier batch: `observeClassifier` on the supplied pre-forward state, images, labels,
selection and environment, then `optimize` on its successful record. -/
def classifierBatch {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output) :
    IO (Except BatchFailure (BatchResult optimize)) :=
  composeBatch (observeClassifier B hB cfg sel env state images labels) optimize

/-- Coupled-L2 Adam batch: `observedAdam lam` with the supplied states. -/
def adamBatch (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    IO (Except BatchFailure
      (BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
        observedAdam lam observed states))) :=
  classifierBatch B hB cfg sel env state images labels
    (fun observed => observedAdam lam observed states)

/-- AdamW batch: `observedAdamW` with the supplied states. -/
def adamWBatch
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    IO (Except BatchFailure
      (BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
        observedAdamW observed states))) :=
  classifierBatch B hB cfg sel env state images labels
    (fun observed => observedAdamW observed states)

/-- Coupled SGD batch: `observedSGD α lam η` with the supplied states. -/
def sgdBatch (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    IO (Except BatchFailure
      (BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
        observedSGD α lam η observed states))) :=
  classifierBatch B hB cfg sel env state images labels
    (fun observed => observedSGD α lam η observed states)

/-- Decoupled SGDW batch: `observedSGDW α lam η` with the supplied states. -/
def sgdwBatch (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    IO (Except BatchFailure
      (BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
        observedSGDW α lam η observed states))) :=
  classifierBatch B hB cfg sel env state images labels
    (fun observed => observedSGDW α lam η observed states)

/-- `observeClassifier` can return an objective failure only when `lossAndDirections` returned
it. -/
theorem observeClassifier_returned_error (failure : ObjectiveFailure)
    (returned : MonadAttach.CanReturn (observeClassifier B hB cfg sel env state images labels)
      (.error failure)) :
    ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure := by
  cases computed :
      ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels with
  | error failure' =>
      rw [observeClassifier_of_error B hB cfg sel env state images labels failure' computed]
        at returned
      have same : failure = failure' := Except.error.inj (canReturn_io_pure returned)
      rw [same]
  | ok objective =>
      rw [observeClassifier_of_ok B hB cfg sel env state images labels objective computed]
        at returned
      obtain ⟨_, _, hpure⟩ := canReturn_io_bind returned
      have impossible := canReturn_io_pure hpure
      cases impossible

/-- An objective failure is returned as `.objective`, unchanged, before any observer runs. -/
theorem classifierBatch_objective_error {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output)
    (failure : ObjectiveFailure)
    (failed : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure) :
    classifierBatch B hB cfg sel env state images labels optimize =
      pure (.error (.objective failure)) := by
  unfold classifierBatch composeBatch
  rw [observeClassifier_of_error B hB cfg sel env state images labels failure failed]
  all_goals
    first
      | rfl
      | (funext s; rfl)

/-- When the objective succeeds and the actual observer action throws `e` from world token `s`,
the batch throws `e` with the same world-token result. -/
theorem classifierBatch_observer_error {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output)
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (s s₁ : Void IO.RealWorld) (e : IO.Error)
    (failed : classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) objective s =
      EST.Out.error e s₁) :
    classifierBatch B hB cfg sel env state images labels optimize s = EST.Out.error e s₁ := by
  have observeFailed :
      observeClassifier B hB cfg sel env state images labels s = EST.Out.error e s₁ := by
    rw [observeClassifier_of_ok B hB cfg sel env state images labels objective success]
    exact io_bind_error (io_attach_error failed)
  exact composeBatch_error_world (optimize := optimize) observeFailed

/-- The batch throws exactly when `observeClassifier` throws, with the same error and world-token
result. -/
theorem classifierBatch_error_iff {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output)
    (s s₁ : Void IO.RealWorld) (e : IO.Error) :
    classifierBatch B hB cfg sel env state images labels optimize s = EST.Out.error e s₁ ↔
      observeClassifier B hB cfg sel env state images labels s = EST.Out.error e s₁ :=
  composeBatch_error_iff (observeClassifier B hB cfg sel env state images labels) optimize s s₁ e

/-- A possible return `.error (.objective failure)` arises only from
`lossAndDirections … = .error failure`. -/
theorem classifierBatch_returned_objective {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output)
    (failure : ObjectiveFailure)
    (returned : MonadAttach.CanReturn
      (classifierBatch B hB cfg sel env state images labels optimize)
      (.error (.objective failure))) :
    ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure := by
  obtain ⟨value, hobserve, hresult⟩ :=
    (composeBatch_canReturn (observeClassifier B hB cfg sel env state images labels) optimize
      _).1 returned
  cases value with
  | error failure' =>
      have same := hresult.trans (afterObserve_error optimize failure')
      cases same
      exact observeClassifier_returned_error B hB cfg sel env state images labels _ hobserve
  | ok observed =>
      cases hopt : optimize observed with
      | error message =>
          have impossible := hresult.trans ((afterObserve_ok optimize observed).trans
            (optimizePhase_of_error optimize observed message hopt))
          cases impossible
      | ok output =>
          have impossible := hresult.trans ((afterObserve_ok optimize observed).trans
            (optimizePhase_of_ok optimize observed output hopt))
          cases impossible

/-- If the optimizer succeeds on every record, no possible return is an optimizer failure. -/
theorem classifierBatch_no_optimizer_error {Output : Type}
    (optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output)
    (succeeds : ∀ observed, ∃ output, optimize observed = .ok output) (message : String) :
    ¬ MonadAttach.CanReturn (classifierBatch B hB cfg sel env state images labels optimize)
      (.error (.optimizer message)) := by
  intro returned
  obtain ⟨value, _, hresult⟩ :=
    (composeBatch_canReturn (observeClassifier B hB cfg sel env state images labels) optimize
      _).1 returned
  cases value with
  | error failure =>
      have impossible := hresult.trans (afterObserve_error optimize failure)
      cases impossible
  | ok observed =>
      obtain ⟨output, hopt⟩ := succeeds observed
      have impossible := hresult.trans ((afterObserve_ok optimize observed).trans
        (optimizePhase_of_ok optimize observed output hopt))
      cases impossible

/-! #### The four methods: error behavior -/

theorem adamBatch_objective_error (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (failure : ObjectiveFailure)
    (failed : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure) :
    adamBatch B hB cfg sel env state images labels lam states =
      pure (.error (.objective failure)) :=
  classifierBatch_objective_error B hB cfg sel env state images labels
    (fun observed => observedAdam lam observed states) failure failed

theorem adamWBatch_objective_error
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (failure : ObjectiveFailure)
    (failed : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure) :
    adamWBatch B hB cfg sel env state images labels states =
      pure (.error (.objective failure)) :=
  classifierBatch_objective_error B hB cfg sel env state images labels
    (fun observed => observedAdamW observed states) failure failed

theorem sgdBatch_objective_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (failure : ObjectiveFailure)
    (failed : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure) :
    sgdBatch B hB cfg sel env state images labels α lam η states =
      pure (.error (.objective failure)) :=
  classifierBatch_objective_error B hB cfg sel env state images labels
    (fun observed => observedSGD α lam η observed states) failure failed

theorem sgdwBatch_objective_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (failure : ObjectiveFailure)
    (failed : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .error failure) :
    sgdwBatch B hB cfg sel env state images labels α lam η states =
      pure (.error (.objective failure)) :=
  classifierBatch_objective_error B hB cfg sel env state images labels
    (fun observed => observedSGDW α lam η observed states) failure failed

theorem adamBatch_observer_error (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (s s₁ : Void IO.RealWorld) (e : IO.Error)
    (failed : classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) objective s =
      EST.Out.error e s₁) :
    adamBatch B hB cfg sel env state images labels lam states s = EST.Out.error e s₁ :=
  classifierBatch_observer_error B hB cfg sel env state images labels
    (fun observed => observedAdam lam observed states) objective success s s₁ e failed

theorem adamWBatch_observer_error
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (s s₁ : Void IO.RealWorld) (e : IO.Error)
    (failed : classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) objective s =
      EST.Out.error e s₁) :
    adamWBatch B hB cfg sel env state images labels states s = EST.Out.error e s₁ :=
  classifierBatch_observer_error B hB cfg sel env state images labels
    (fun observed => observedAdamW observed states) objective success s s₁ e failed

theorem sgdBatch_observer_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (s s₁ : Void IO.RealWorld) (e : IO.Error)
    (failed : classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) objective s =
      EST.Out.error e s₁) :
    sgdBatch B hB cfg sel env state images labels α lam η states s = EST.Out.error e s₁ :=
  classifierBatch_observer_error B hB cfg sel env state images labels
    (fun observed => observedSGD α lam η observed states) objective success s s₁ e failed

theorem sgdwBatch_observer_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (objective : ModernClassifierObjective.ObjectiveResult B hB cfg Δ)
    (success : ModernClassifierObjective.lossAndDirections B hB cfg sel env state images labels =
      .ok objective)
    (s s₁ : Void IO.RealWorld) (e : IO.Error)
    (failed : classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) objective s =
      EST.Out.error e s₁) :
    sgdwBatch B hB cfg sel env state images labels α lam η states s = EST.Out.error e s₁ :=
  classifierBatch_observer_error B hB cfg sel env state images labels
    (fun observed => observedSGDW α lam η observed states) objective success s s₁ e failed

theorem adamBatch_no_optimizer_error (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (message : String) :
    ¬ MonadAttach.CanReturn (adamBatch B hB cfg sel env state images labels lam states)
      (.error (.optimizer message)) :=
  classifierBatch_no_optimizer_error B hB cfg sel env state images labels
    (fun observed => observedAdam lam observed states)
    (fun observed => ⟨_, observedAdam_eq lam observed states⟩) message

theorem adamWBatch_no_optimizer_error
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (message : String) :
    ¬ MonadAttach.CanReturn (adamWBatch B hB cfg sel env state images labels states)
      (.error (.optimizer message)) :=
  classifierBatch_no_optimizer_error B hB cfg sel env state images labels
    (fun observed => observedAdamW observed states)
    (fun observed => ⟨_, observedAdamW_eq observed states⟩) message

theorem sgdBatch_no_optimizer_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (message : String) :
    ¬ MonadAttach.CanReturn (sgdBatch B hB cfg sel env state images labels α lam η states)
      (.error (.optimizer message)) :=
  classifierBatch_no_optimizer_error B hB cfg sel env state images labels
    (fun observed => observedSGD α lam η observed states)
    (fun observed => ⟨_, observedSGD_eq α lam η observed states⟩) message

theorem sgdwBatch_no_optimizer_error (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (message : String) :
    ¬ MonadAttach.CanReturn (sgdwBatch B hB cfg sel env state images labels α lam η states)
      (.error (.optimizer message)) :=
  classifierBatch_no_optimizer_error B hB cfg sel env state images labels
    (fun observed => observedSGDW α lam η observed states)
    (fun observed => ⟨_, observedSGDW_eq α lam η observed states⟩) message

end Actions

/-! ### Results of a successful classifier batch -/

section Results

variable {Δ : Type} {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}
  {sel : ModernShakeClassifier.BlockSelection Binary32 Δ B} {env : Δ}
  {state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)}
  {images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B)}
  {labels : Fin B → Fin 10}

/-- The next parameter and buffer tensors, in the order of `classifierShapes`. -/
def BatchResult.tensors {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {optimize : ClassifierObserved B hB cfg sel env state images labels →
      Except String (OptimizerOutput State Binary32
        (ModernShakeClassifier.classifierShapes B hB cfg))}
    (batch : BatchResult optimize) :
    TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  batch.output.tensors

/-- The next optimizer states, updated or retained, in the order of `classifierShapes`. -/
def BatchResult.optimizerStates {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    {optimize : ClassifierObserved B hB cfg sel env state images labels →
      Except String (OptimizerOutput State Binary32
        (ModernShakeClassifier.classifierShapes B hB cfg))}
    (batch : BatchResult optimize) :
    StateList State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg) :=
  batch.output.optimizerStates

/-- The loss of the objective whose directions the optimizer used. -/
def BatchResult.loss {Output : Type}
    {optimize : ClassifierObserved B hB cfg sel env state images labels → Except String Output}
    (batch : BatchResult optimize) : TorchLean.Tensor Binary32 Shape.scalar :=
  batch.observed.objective.loss

/-- The outcome of a successful batch whose optimizer applies the per-position operation `update`
with the supplied `states`. The output is the flag-gated traversal over the record's returned
observer state and its objective's reverse directions, and is positionally characterized: at a
trainable position, the step on the pre-forward `state` tensor; at every other position, the tensor
returned by the actual observer action. The record's provenance is kept. The loss is the loss entry
of the pure evaluation of the same built graph on the supplied inputs, and the reverse directions
are the leading state block of that graph's dense reverse seeded at the same loss index. -/
def BatchOutcome {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State Binary32 s → TorchLean.Tensor Binary32 s →
      TorchLean.Tensor Binary32 s → Optim.Step Binary32 s (State Binary32 s))
    (states : StateList State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    {optimize : ClassifierObserved B hB cfg sel env state images labels →
      Except String (OptimizerOutput State Binary32
        (ModernShakeClassifier.classifierShapes B hB cfg))}
    (batch : BatchResult optimize) : Prop :=
  batch.output = updateByFlags update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
      batch.observed.run.after batch.observed.objective.reverseDirections states ∧
    PositionalUpdate update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state
      batch.observed.run.after batch.observed.objective.reverseDirections states batch.output ∧
    ObservedProvenance batch.observed ∧
    batch.loss =
      Proofs.getIdx (Proofs.Autograd.Algebra.GraphData.eval batch.observed.objective.graph.data
        (ModernClassifierObjective.objectiveInputPack B hB cfg state images labels) env)
        batch.observed.objective.lossIndex ∧
    batch.observed.objective.reverseDirections =
      ModernClassifierObjective.leadingBlock (ModernShakeClassifier.classifierShapes B hB cfg)
        [ModernClassifierObjective.imageShape B, [B, 10]]
        (Proofs.Autograd.Algebra.GraphData.backpropAllCtx batch.observed.objective.graph.data
          (ModernClassifierObjective.objectiveInputPack B hB cfg state images labels) env
          (ModernClassifierObjective.objectiveSeed batch.observed.objective.lossIndex))

/-- The generic composition: every successful batch of an optimizer that is the flag-gated
traversal of `update` on every record has `BatchOutcome`. The output equation comes from the
record's `optimized` field and the optimizer's success equation; the positional result from
`observed_positional`; the provenance from `observed_provenance`; the loss and direction
identities from `lossAndDirections_success` and the record's `success`. -/
theorem classifierBatch_outcome {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State Binary32 s → TorchLean.Tensor Binary32 s →
      TorchLean.Tensor Binary32 s → Optim.Step Binary32 s (State Binary32 s))
    (states : StateList State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg))
    {optimize : ClassifierObserved B hB cfg sel env state images labels →
      Except String (OptimizerOutput State Binary32
        (ModernShakeClassifier.classifierShapes B hB cfg))}
    (traversal : ∀ observed : ClassifierObserved B hB cfg sel env state images labels,
      optimize observed =
        .ok (updateByFlags update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
          observed.run.after observed.objective.reverseDirections states))
    (batch : BatchResult optimize) :
    BatchOutcome update states batch := by
  have houtput : batch.output =
      updateByFlags update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
        batch.observed.run.after batch.observed.objective.reverseDirections states :=
    Except.ok.inj (batch.optimized.symm.trans (traversal batch.observed))
  obtain ⟨_, _, _, _, _, _, hloss, _, hreverse, _⟩ :=
    ModernClassifierObjective.lossAndDirections_success B hB cfg sel env state images labels
      batch.observed.objective batch.observed.success
  refine ⟨houtput, ?_, observed_provenance batch.observed, hloss, hreverse⟩
  rw [houtput]
  exact observed_positional update batch.observed states

/-! #### The four methods: outcome and provenance -/

theorem adamBatch_outcome (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedAdam lam observed states)) :
    BatchOutcome (State := AdamFamily Binary32) (adamCoupledStep lam) states batch :=
  classifierBatch_outcome (State := AdamFamily Binary32) (adamCoupledStep lam) states
    (optimize := fun observed => observedAdam lam observed states)
    (fun observed => observedAdam_eq lam observed states) batch

theorem adamWBatch_outcome
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedAdamW observed states)) :
    BatchOutcome (State := AdamWFamily Binary32) adamWStep states batch :=
  classifierBatch_outcome (State := AdamWFamily Binary32) adamWStep states
    (optimize := fun observed => observedAdamW observed states)
    (fun observed => observedAdamW_eq observed states) batch

theorem sgdBatch_outcome (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedSGD α lam η observed states)) :
    BatchOutcome (State := Optim.MomentumSGD.State) (sgdStep α lam η) states batch :=
  classifierBatch_outcome (State := Optim.MomentumSGD.State) (sgdStep α lam η) states
    (optimize := fun observed => observedSGD α lam η observed states)
    (fun observed => observedSGD_eq α lam η observed states) batch

theorem sgdwBatch_outcome (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedSGDW α lam η observed states)) :
    BatchOutcome (State := Optim.MomentumSGD.State) (sgdwStep α lam η) states batch :=
  classifierBatch_outcome (State := Optim.MomentumSGD.State) (sgdwStep α lam η) states
    (optimize := fun observed => observedSGDW α lam η observed states)
    (fun observed => observedSGDW_eq α lam η observed states) batch

/-- Every possible successful return of the Adam batch holds a record that the same
`observeClassifier` call can return, and has the composed outcome. -/
theorem adamBatch_returned (lam : Binary32)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedAdam lam observed states))
    (returned : MonadAttach.CanReturn (adamBatch B hB cfg sel env state images labels lam states)
      (.ok batch)) :
    MonadAttach.CanReturn (observeClassifier B hB cfg sel env state images labels)
        (.ok batch.observed) ∧
      BatchOutcome (State := AdamFamily Binary32) (adamCoupledStep lam) states batch :=
  ⟨composeBatch_returned_ok (observeClassifier B hB cfg sel env state images labels)
      (fun observed => observedAdam lam observed states) batch returned,
    adamBatch_outcome lam states batch⟩

theorem adamWBatch_returned
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedAdamW observed states))
    (returned : MonadAttach.CanReturn (adamWBatch B hB cfg sel env state images labels states)
      (.ok batch)) :
    MonadAttach.CanReturn (observeClassifier B hB cfg sel env state images labels)
        (.ok batch.observed) ∧
      BatchOutcome (State := AdamWFamily Binary32) adamWStep states batch :=
  ⟨composeBatch_returned_ok (observeClassifier B hB cfg sel env state images labels)
      (fun observed => observedAdamW observed states) batch returned,
    adamWBatch_outcome states batch⟩

theorem sgdBatch_returned (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedSGD α lam η observed states))
    (returned : MonadAttach.CanReturn
      (sgdBatch B hB cfg sel env state images labels α lam η states) (.ok batch)) :
    MonadAttach.CanReturn (observeClassifier B hB cfg sel env state images labels)
        (.ok batch.observed) ∧
      BatchOutcome (State := Optim.MomentumSGD.State) (sgdStep α lam η) states batch :=
  ⟨composeBatch_returned_ok (observeClassifier B hB cfg sel env state images labels)
      (fun observed => observedSGD α lam η observed states) batch returned,
    sgdBatch_outcome α lam η states batch⟩

theorem sgdwBatch_returned (α lam η : Binary32)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg))
    (batch : BatchResult (fun observed : ClassifierObserved B hB cfg sel env state images labels =>
      observedSGDW α lam η observed states))
    (returned : MonadAttach.CanReturn
      (sgdwBatch B hB cfg sel env state images labels α lam η states) (.ok batch)) :
    MonadAttach.CanReturn (observeClassifier B hB cfg sel env state images labels)
        (.ok batch.observed) ∧
      BatchOutcome (State := Optim.MomentumSGD.State) (sgdwStep α lam η) states batch :=
  ⟨composeBatch_returned_ok (observeClassifier B hB cfg sel env state images labels)
      (fun observed => observedSGDW α lam η observed states) batch returned,
    sgdwBatch_outcome α lam η states batch⟩

end Results

end ModernClassifierTrainingBatch
