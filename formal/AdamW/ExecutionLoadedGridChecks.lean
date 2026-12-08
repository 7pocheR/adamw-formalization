import AdamW.ExecutionLoadedGrid
import AdamW.ExecutionCoordinatesChecks
import AdamW.ExecutionChecks

namespace AdamW.Execution.LoadedGridChecks

open Coordinates ExperimentDesign ExperimentComparisons

def grid : ParameterGrid 1 1 where
  learningRate _ := 1 / 10
  decay _ := 1 / 10
  learningRate_unique := fun a b _ => Subsingleton.elim a b
  decay_unique := fun a b _ => Subsingleton.elim a b

def tenth : FiniteCoordinate (1 / 10) :=
  ⟨⟨"0.1"⟩, tenthWord, 3602879701896397 / 36028797018963968,
    tenth_corresponds, tenthWord_value⟩

def loading : GridLoading grid := ⟨fun _ => tenth, fun _ => tenth⟩

theorem accepts_tenth :
    (finiteCoordinate? (1 / 10) ⟨"0.1"⟩ tenthWord).map FiniteCoordinate.value =
      some (3602879701896397 / 36028797018963968) := by
  decide +kernel

theorem rejects_wrong_word :
    (finiteCoordinate? (1 / 10) ⟨"0.1"⟩ (0x3FB9999999999999 : Coordinates.LoadedWord)).isNone =
      true := by
  decide +kernel

theorem rejects_other_nominal :
    (finiteCoordinate? (1 / 20) ⟨"0.1"⟩ tenthWord).isNone = true := by
  decide +kernel

/-- Equal rounded words do not make two distinct decimal coordinates equal. -/
theorem rejects_nearby_token :
    (finiteCoordinate? (1 / 10) ⟨"0.10000000000000001"⟩ tenthWord).isNone = true := by
  decide +kernel

theorem runtime_rate_is_loaded :
    (loading.options Synthetic.adamwBase (0, 0)).learningRate =
      3602879701896397 / 36028797018963968 := rfl

theorem runtime_rate_not_nominal :
    (loading.options Synthetic.adamwBase (0, 0)).learningRate ≠ grid.learningRate 0 :=
  tenthWord_value_ne

theorem accepts_loaded_options :
    loading.matchesOptions Synthetic.adamwBase (0, 0)
      (loading.options Synthetic.adamwBase (0, 0)) = true := by
  simp [GridLoading.matchesOptions]

theorem rejects_nominal_options :
    loading.matchesOptions Synthetic.adamwBase (0, 0)
      (gridOptions Synthetic.adamwBase grid (0, 0)) = false :=
  loading.nominal_options_rejected _ _ tenthWord_value_ne

theorem rejects_other_seed :
    loading.matchesOptions Synthetic.adamwBase (0, 0)
      { loading.options Synthetic.adamwBase (0, 0) with seed := 1 } = false := by
  decide +kernel

theorem key_contains_loaded_options :
    (Synthetic.ctx.key (loading.options Synthetic.adamwBase (0, 0))).options.learningRate =
      3602879701896397 / 36028797018963968 := rfl

/-- Two distinct decimal coordinates can have the same rounded runtime value. -/
def collisionGrid : ParameterGrid 2 1 where
  learningRate i := if i = 0 then 1 / 10 else 10000000000000001 / 100000000000000000
  decay _ := 1 / 10
  learningRate_unique := by decide +kernel
  decay_unique := fun a b _ => Subsingleton.elim a b

def collisionLoading : GridLoading collisionGrid where
  rate i := {
    token := ⟨if i = 0 then "0.1" else "0.10000000000000001"⟩
    word := tenthWord
    value := 3602879701896397 / 36028797018963968
    corresponds := by fin_cases i <;> decide +kernel
    finite := tenthWord_value }
  decay _ := tenth

theorem rounded_collision :
    collisionGrid.learningRate 0 ≠ collisionGrid.learningRate 1 ∧
    collisionLoading.options Synthetic.adamwBase (0, 0) =
      collisionLoading.options Synthetic.adamwBase (1, 0) ∧
    ¬ collisionLoading.Separated := by
  decide +kernel

end AdamW.Execution.LoadedGridChecks
