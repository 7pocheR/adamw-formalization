import ModernClassifierOptimizerTransport

/-!
# Checks for the optimizer-state transport

No network, objective or optimizer update is evaluated, and no position of the classifier state
list is expanded.

* Retention along every equality of a two-position shape list (`cast_retains`): a trained AdamW
  state keeps its counter `5` and its first moment, and a frozen state keeps its whole contents.
* Not an initialization. The moved list is not the library-initialized list for any setting and
  tensors: that list has counter zero (`cast_not_initialized`) and zero first moments
  (`cast_not_initialized_of_moment`, for a nonzero first moment).
* The actual classifier transport (`transport_not_initialized`): a state list with a nonzero
  counter at some position is not a library-initialized list at the next batch size, so the
  transport cannot be confused with reinitializing the optimizer for a final partial batch.
-/

noncomputable section

namespace ModernClassifierOptimizerTransportChecks

open Spec TorchLean
open Runtime.Autograd.Model.Optim (StateList)
open ModernClassifierOptimizer ModernClassifierOptimizerSetup ModernClassifierOptimizerTransport

/-- A length-two vector position and a scalar position. -/
abbrev smallShapes : List Shape := [Shape.dim 2 Shape.scalar, Shape.scalar]

/-- A trained AdamW state at position zero and a frozen AdamW state at position one. -/
def trainedThenFrozen {R : Type} [TorchLean.Storage R] [Context R]
    (trained : Optim.AdamW.State R (Shape.dim 2 Shape.scalar))
    (frozen : Optim.AdamW.State R Shape.scalar) : StateList (AdamWFamily R) R smallShapes :=
  .cons trained (.cons frozen .nil)

/-- Along every equality of shape lists, the trained state keeps its counter and its first moment,
and the frozen state keeps its whole contents. -/
theorem cast_retains {R : Type} [TorchLean.Storage R] [Context R]
    (trained : Optim.AdamW.State R (Shape.dim 2 Shape.scalar)) (five : trained.stepCount = 5)
    (frozen : Optim.AdamW.State R Shape.scalar) {ss' : List Shape} (h : smallShapes = ss') :
    (stateAt (castStates h (trainedThenFrozen trained frozen))
        (Fin.cast (congrArg List.length h) ⟨0, by decide⟩)).stepCount = 5 ∧
      HEq (stateAt (castStates h (trainedThenFrozen trained frozen))
          (Fin.cast (congrArg List.length h) ⟨0, by decide⟩)).firstMoment
        trained.firstMoment ∧
      HEq (stateAt (castStates h (trainedThenFrozen trained frozen))
          (Fin.cast (congrArg List.length h) ⟨1, by decide⟩))
        frozen := by
  refine ⟨?_, ?_, ?_⟩
  · exact (read_castStates (State := AdamWFamily R) (fun state => state.stepCount) h
      (trainedThenFrozen trained frozen) ⟨0, by decide⟩).trans five
  · exact readShaped_castStates_heq (State := AdamWFamily R) (fun state => state.firstMoment) h
      (trainedThenFrozen trained frozen) ⟨0, by decide⟩
  · exact stateAt_castStates_heq h (trainedThenFrozen trained frozen) ⟨1, by decide⟩

/-- The moved list is not a library-initialized list: position zero keeps counter `5`, while every
initialized position has counter zero. -/
theorem cast_not_initialized {R : Type} [TorchLean.Storage R] [Context R]
    (trained : Optim.AdamW.State R (Shape.dim 2 Shape.scalar)) (five : trained.stepCount = 5)
    (frozen : Optim.AdamW.State R Shape.scalar) {ss' : List Shape} (h : smallShapes = ss')
    (setting : AdamWSetting R) (tensors : TorchLean.TensorPack R ss') :
    castStates h (trainedThenFrozen trained frozen) ≠ initAdamW setting tensors := by
  intro equal
  have moved := (cast_retains trained five frozen h).1
  rw [equal] at moved
  obtain ⟨_, _, _, _, _, initial, _⟩ :=
    initAdamW_at setting tensors (Fin.cast (congrArg List.length h) ⟨0, by decide⟩)
  exact absurd (moved.symm.trans initial) (by decide)

/-- The moved list is not a library-initialized list when the trained first moment is nonzero:
every initialized position has zero moments. -/
theorem cast_not_initialized_of_moment {R : Type} [TorchLean.Storage R] [Context R]
    (trained : Optim.AdamW.State R (Shape.dim 2 Shape.scalar))
    (moving : trained.firstMoment ≠ TorchLean.Tensor.full (Shape.dim 2 Shape.scalar) 0)
    (frozen : Optim.AdamW.State R Shape.scalar) {ss' : List Shape} (h : smallShapes = ss')
    (setting : AdamWSetting R) (tensors : TorchLean.TensorPack R ss') :
    castStates h (trainedThenFrozen trained frozen) ≠ initAdamW setting tensors := by
  subst h
  intro equal
  have moment : trained.firstMoment =
      (stateAt (initAdamW setting tensors) ⟨0, by decide⟩).firstMoment :=
    congrArg (fun states : StateList (AdamWFamily R) R smallShapes =>
      (stateAt states ⟨0, by decide⟩).firstMoment) equal
  obtain ⟨_, _, _, _, _, _, initial, _⟩ := initAdamW_at setting tensors ⟨0, by decide⟩
  exact moving (moment.trans initial)

/-- The actual classifier transport. A state list at batch size `B` with a nonzero counter at some
position, moved to batch size `B'`, is not the library-initialized list at `B'` for any setting
and tensors. -/
theorem transport_not_initialized {R : Type} [TorchLean.Storage R] [Context R] {B : Nat}
    {hB : 0 < B} {cfg : ModernShakeClassifier.ClassifierConfig} (B' : Nat) (hB' : 0 < B')
    (states : StateList (AdamWFamily R) R (ModernShakeClassifier.classifierShapes B hB cfg))
    (i : Fin (ModernShakeClassifier.classifierShapes B hB cfg).length)
    (started : (stateAt states i).stepCount ≠ 0) (setting : AdamWSetting R)
    (tensors : TorchLean.TensorPack R (ModernShakeClassifier.classifierShapes B' hB' cfg)) :
    transportStates B' hB' states ≠ initAdamW setting tensors := by
  intro equal
  have moved := read_transportStates (State := AdamWFamily R) (fun state => state.stepCount)
    B' hB' states i
  rw [equal] at moved
  obtain ⟨_, _, _, _, _, initial, _⟩ := initAdamW_at setting tensors
    (Fin.cast (congrArg List.length
      (ModernClassifierStateTransport.classifierShapes_batch_eq B B' hB hB' cfg)) i)
  exact started (moved.symm.trans initial)

end ModernClassifierOptimizerTransportChecks
