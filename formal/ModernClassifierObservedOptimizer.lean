import ModernClassifierObservers
import ModernClassifierOptimizer

/-!
The designated optimizer step on one observed classifier batch: the optimizer receives the state
returned by the actual observer action of a `ClassifierObserved` record, and the directions of the
same record's objective.

**Problem closed here.** The classifier applications of `ModernClassifierOptimizer`
(`classifierAdam`, `classifierAdamW`, `classifierSGD`, `classifierSGDW`) take an objective and a
post-observer pack `afterObservers` as independent arguments, so nothing there ties the pack to the
objective. The functions here take one record `observed` and pass `observed.objective` and
`observed.run.after` to those same wrappers; they take no other tensor pack.

- `observedAdam lam`, `observedAdamW`, `observedSGD α lam η`, `observedSGDW α lam η`: the four
  existing classifier wrappers applied to `observed.objective`, `observed.run.after` and supplied
  optimizer states, with the method's explicit coefficients.
- `observedAdam_eq`, ...: each succeeds, with the flag-gated traversal over
  `observed.objective.reverseDirections`, by the existing `classifierAdam_success`, ... and
  `observed.success`.

**Positional characterization.** `PositionalUpdate update flags supplied returned directions
states output` is declared over abstract shape lists. At a position flagged `true`, the output
tensor and optimizer state are those of the actual per-position operation `update` on that
position's supplied optimizer state, its `supplied` tensor and its direction. At every other
position, the output tensor is the `returned` tensor and the optimizer state is the supplied one.
`updateByFlags_positional` proves it for the traversal whenever `returned` agrees with `supplied` at
the positions flagged `true`, reusing `updateByFlags_trainable` and `updateByFlags_frozen`;
`observerRun_positional` instantiates that agreement with any observer run record
(`ObserverRun.trainable_get`). For the classifier, `observed_positional` instantiates it with
`supplied` the pre-forward `state` given to `lossAndDirections`, `returned` the record's
`observed.run.after` and the directions `observed.objective.reverseDirections`, using
`ClassifierObserved.trainable`.

**Provenance kept.** `ObservedProvenance observed` is the record's whole-action relation
`MonadAttach.CanReturn (classifierObservers observed.objective) observed.run` together with its
unrolling `ReturnedRun` from the supplied `state` over the recorded forward values of the same
compilation (`ClassifierObserved.returned_classifierObservers`, `ClassifierObserved.returned_run`).
Each method's composition theorem (`observedAdam_composition`, ...) states success, the positional
characterization and this provenance.

**Scope.** This is part of the designated immutable application. No equality with the library's
mutable, alias-aware `ParamList` trainer, and no agreement with native, GPU or PyTorch execution,
is asserted. The relation `MonadAttach.CanReturn` is a logical possible return of the Lean
definitions, not evidence of a realized execution, not uniqueness and not success from every world
token or on other inputs. Nothing here identifies BatchNorm formulas or the content of the
registered callbacks, proves observer success, initializes a network or optimizer states, selects a
schedule, integrates randomness, transports optimizer states between batch sizes, builds a training
loop, or relates the binary32 applications to the exact-real recurrences.
-/

namespace ModernClassifierObservedOptimizer

open Spec TorchLean
open Runtime.Autograd.TypedGraph
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierEvaluation (Binary32)
open ModernClassifierObservers
open ModernClassifierOptimizer

/-! ### Positional outcome of one flag-gated step -/

/-- The positional outcome of one flag-gated optimizer step whose tensor input is `returned`.
At a position flagged `true`, the actual per-position operation `update` on that position's
supplied optimizer state, its `supplied` tensor and its direction. At every other position, the
`returned` tensor and the supplied optimizer state, unchanged. -/
structure PositionalUpdate {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape}
    (supplied returned directions : TorchLean.TensorPack R ss) (states : StateList State R ss)
    (output : OptimizerOutput State R ss) : Prop where
  /-- Positions flagged `true`: the update of the supplied tensor at its direction. -/
  trainable : ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
    output.tensors.get ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (supplied.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).parameters ∧
      stateAt output.optimizerStates ⟨i, hi⟩ =
        (update (stateAt states ⟨i, hi⟩) (supplied.get ⟨i, hi⟩)
          (directions.get ⟨i, hi⟩)).optimizerState
  /-- Every other position: the returned tensor and the supplied optimizer state. -/
  frozen : ∀ (i : Nat) (hi : i < ss.length), flags[i]? ≠ some true →
    output.tensors.get ⟨i, hi⟩ = returned.get ⟨i, hi⟩ ∧
      stateAt output.optimizerStates ⟨i, hi⟩ = stateAt states ⟨i, hi⟩

/-- The core composition lemma: the flag-gated traversal over `returned` has the positional
outcome, whenever `returned` agrees with `supplied` at every position flagged `true`. -/
theorem updateByFlags_positional {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    (flags : Array Bool) {ss : List Shape}
    (supplied returned directions : TorchLean.TensorPack R ss) (states : StateList State R ss)
    (retained : ∀ (i : Nat) (hi : i < ss.length), flags[i]? = some true →
      returned.get ⟨i, hi⟩ = supplied.get ⟨i, hi⟩) :
    PositionalUpdate update flags supplied returned directions states
      (updateByFlags update flags 0 returned directions states) := by
  refine ⟨fun i hi isTrainable => ?_, fun i hi isFrozen => ?_⟩
  · have hupdate := updateByFlags_trainable update flags 0 returned directions states i hi
      (by rw [Nat.zero_add]; exact isTrainable)
    rw [retained i hi isTrainable] at hupdate
    exact hupdate
  · exact updateByFlags_frozen update flags 0 returned directions states i hi
      (by rw [Nat.zero_add]; exact isFrozen)

/-- Any observer run record, composed with the traversal under the same flags: positions flagged
`true` are updated at the run's starting tensor, which the run keeps; every other position keeps
the run's returned tensor and its optimizer state. -/
theorem observerRun_positional {R : Type} [TorchLean.Storage R]
    {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State R s → TorchLean.Tensor R s → TorchLean.Tensor R s →
      Optim.Step R s (State R s))
    {flags : Array Bool} {ss : List Shape} {observers : List (GraphM.BufferUpdate R)}
    {before : TorchLean.TensorPack R ss} (run : ObserverRun flags observers before)
    (directions : TorchLean.TensorPack R ss) (states : StateList State R ss) :
    PositionalUpdate update flags before run.after directions states
      (updateByFlags update flags 0 run.after directions states) :=
  updateByFlags_positional update flags before run.after directions states
    (fun i hi trainable => run.trainable_get i hi trainable)

/-! ### The classifier -/

section Classifier

variable {Δ : Type} {B : Nat} {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig}
  {sel : ModernShakeClassifier.BlockSelection Binary32 Δ B} {env : Δ}
  {state : TorchLean.TensorPack Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)}
  {images : TorchLean.Tensor Binary32 (ModernClassifierObjective.imageShape B)}
  {labels : Fin B → Fin 10}

/-- Coupled-L2 Adam on one observed batch: `classifierAdam` with the record's own objective and
the record's returned observer state. -/
def observedAdam (lam : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  classifierAdam B hB cfg lam observed.objective observed.run.after states

/-- AdamW on one observed batch. -/
def observedAdamW (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  classifierAdamW B hB cfg observed.objective observed.run.after states

/-- Coupled SGD with momentum on one observed batch. -/
def observedSGD (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  classifierSGD B hB cfg α lam η observed.objective observed.run.after states

/-- Decoupled SGDW with momentum on one observed batch. -/
def observedSGDW (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    Except String (OptimizerOutput Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :=
  classifierSGDW B hB cfg α lam η observed.objective observed.run.after states

/-! #### Success, from the record's own `success` -/

theorem observedAdam_eq (lam : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    observedAdam lam observed states =
      .ok (updateByFlags (State := AdamFamily Binary32) (adamCoupledStep lam)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 observed.run.after
        observed.objective.reverseDirections states) :=
  classifierAdam_success B hB cfg sel env state images labels observed.objective observed.success
    lam observed.run.after states

theorem observedAdamW_eq (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    observedAdamW observed states =
      .ok (updateByFlags (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 observed.run.after
        observed.objective.reverseDirections states) :=
  classifierAdamW_success B hB cfg sel env state images labels observed.objective
    observed.success observed.run.after states

theorem observedSGD_eq (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    observedSGD α lam η observed states =
      .ok (updateByFlags (State := Optim.MomentumSGD.State) (sgdStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 observed.run.after
        observed.objective.reverseDirections states) :=
  classifierSGD_success B hB cfg sel env state images labels observed.objective observed.success
    α lam η observed.run.after states

theorem observedSGDW_eq (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    observedSGDW α lam η observed states =
      .ok (updateByFlags (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0 observed.run.after
        observed.objective.reverseDirections states) :=
  classifierSGDW_success B hB cfg sel env state images labels observed.objective
    observed.success α lam η observed.run.after states

/-! #### The generic classifier composition -/

/-- For any per-position operation, the traversal over the record's returned observer state and
its objective's reverse directions has the positional outcome with `supplied` the pre-forward
`state` given to `lossAndDirections` and `returned` the record's `observed.run.after`. -/
theorem observed_positional {State : (α : Type) → [TorchLean.Storage α] → Shape → Type}
    (update : {s : Shape} → State Binary32 s → TorchLean.Tensor Binary32 s →
      TorchLean.Tensor Binary32 s → Optim.Step Binary32 s (State Binary32 s))
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList State Binary32 (ModernShakeClassifier.classifierShapes B hB cfg)) :
    PositionalUpdate update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state
      observed.run.after observed.objective.reverseDirections states
      (updateByFlags update (ModernShakeClassifier.classifierRequiresGrad B hB cfg) 0
        observed.run.after observed.objective.reverseDirections states) :=
  updateByFlags_positional update _ state observed.run.after observed.objective.reverseDirections
    states (fun i hi trainable => observed.trainable i hi trainable)

/-- The record's provenance of its returned observer state: the whole-action possible-return
relation, and its unrolling from the supplied `state` over the recorded forward values of the same
compilation. -/
def ObservedProvenance (observed : ClassifierObserved B hB cfg sel env state images labels) :
    Prop :=
  MonadAttach.CanReturn
      (classifierObservers (Δ := Δ) (B := B) (hB := hB) (cfg := cfg) observed.objective)
      observed.run ∧
    ReturnedRun (ModernShakeClassifier.classifierRequiresGrad B hB cfg)
      (TorchLean.TensorPack.toShapeErasedArray
        (Proofs.Autograd.Algebra.GraphData.eval observed.objective.graph.data
          (ModernClassifierObjective.objectiveInputPack B hB cfg state images labels) env))
      observed.objective.graph.bufferUpdates.toList state observed.run.writes observed.run.after

/-- Every record carries its provenance (`returned_classifierObservers`, `returned_run`). -/
theorem observed_provenance (observed : ClassifierObserved B hB cfg sel env state images labels) :
    ObservedProvenance observed :=
  ⟨observed.returned_classifierObservers,
    (ModernClassifierObservers.ClassifierObserved.returned_run observed).2.1⟩

/-! #### The four methods -/

/-- Coupled-L2 Adam on one observed batch: success, the positional outcome and the record's
provenance. -/
theorem observedAdam_composition (lam : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    ∃ output, observedAdam lam observed states = .ok output ∧
      PositionalUpdate (State := AdamFamily Binary32) (adamCoupledStep lam)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state observed.run.after
        observed.objective.reverseDirections states output ∧
      ObservedProvenance observed :=
  ⟨_, observedAdam_eq lam observed states,
    observed_positional (State := AdamFamily Binary32) (adamCoupledStep lam) observed states,
    observed_provenance observed⟩

/-- AdamW on one observed batch: success, the positional outcome and the record's provenance. -/
theorem observedAdamW_composition
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList (AdamWFamily Binary32) Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    ∃ output, observedAdamW observed states = .ok output ∧
      PositionalUpdate (State := AdamWFamily Binary32) adamWStep
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state observed.run.after
        observed.objective.reverseDirections states output ∧
      ObservedProvenance observed :=
  ⟨_, observedAdamW_eq observed states,
    observed_positional (State := AdamWFamily Binary32) adamWStep observed states,
    observed_provenance observed⟩

/-- Coupled SGD on one observed batch: success, the positional outcome and the record's
provenance. -/
theorem observedSGD_composition (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    ∃ output, observedSGD α lam η observed states = .ok output ∧
      PositionalUpdate (State := Optim.MomentumSGD.State) (sgdStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state observed.run.after
        observed.objective.reverseDirections states output ∧
      ObservedProvenance observed :=
  ⟨_, observedSGD_eq α lam η observed states,
    observed_positional (State := Optim.MomentumSGD.State) (sgdStep α lam η) observed states,
    observed_provenance observed⟩

/-- Decoupled SGDW on one observed batch: success, the positional outcome and the record's
provenance. -/
theorem observedSGDW_composition (α lam η : Binary32)
    (observed : ClassifierObserved B hB cfg sel env state images labels)
    (states : StateList Optim.MomentumSGD.State Binary32
      (ModernShakeClassifier.classifierShapes B hB cfg)) :
    ∃ output, observedSGDW α lam η observed states = .ok output ∧
      PositionalUpdate (State := Optim.MomentumSGD.State) (sgdwStep α lam η)
        (ModernShakeClassifier.classifierRequiresGrad B hB cfg) state observed.run.after
        observed.objective.reverseDirections states output ∧
      ObservedProvenance observed :=
  ⟨_, observedSGDW_eq α lam η observed states,
    observed_positional (State := Optim.MomentumSGD.State) (sgdwStep α lam η) observed states,
    observed_provenance observed⟩

end Classifier

end ModernClassifierObservedOptimizer
