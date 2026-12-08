import AdamW.EmpiricalV2CoordinateDecode
import AdamW.ExperimentComparisons

/-!
# Ordered coordinate axes and loaded parameter grids

The expected binary64 word is decoded to its exact finite rational value.
Nominals, verbatim tokens, relation tags and words remain separate fields.
Reading an axis preserves its order and multiplicity. Grid projection rejects
rational collisions, including distinct signed-zero words, and identifies all
participating original indices without merging or removing coordinates.

These are component functions for the Expected document. They do not check
Observed option captures, construct the complete document diagnostic report,
or establish native option parsing or execution. The whole importer must also
apply those gates before accepting a source-associated grid.
-/

namespace AdamW.EmpiricalV2

structure LoadedCoordinate where
  declared : CoordinateRecord
  decimal : SignedDecimal
  loaded : Rat
  deriving DecidableEq, Repr

namespace Decode

open EmpiricalWire

def readLoadedCoordinate (v : V) : Option LoadedCoordinate := do
  let ct ← readCheckedCoordinate v
  let loaded ← BinaryFloat.toRat ct.1.expected
  some ⟨ct.1, ct.2, loaded⟩

theorem readLoadedCoordinate_eq_some (v : V) (c : LoadedCoordinate) :
    readLoadedCoordinate v = some c ↔
      readCheckedCoordinate v = some (c.declared, c.decimal) ∧
      BinaryFloat.toRat c.declared.expected = some c.loaded := by
  constructor
  · intro h
    unfold readLoadedCoordinate at h
    obtain ⟨ct, hc, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q, hq, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨hc, hq⟩
  · rintro ⟨hc, hq⟩
    simp only [readLoadedCoordinate, Option.bind_eq_bind, hc, hq, Option.bind_some]

theorem readLoadedCoordinate_sound (v : V) (c : LoadedCoordinate)
    (h : readLoadedCoordinate v = some c) :
    CoordinateFields v c.declared ∧ c.decimal.render = c.declared.token ∧
      relationHolds c.declared c.decimal ∧ SignedNearest c.decimal c.declared.expected ∧
      field? v "expected" = some (writeM c.declared.expected) ∧
      BinaryFloat.toRat c.declared.expected = some c.loaded := by
  obtain ⟨hc, hq⟩ := (readLoadedCoordinate_eq_some _ _).mp h
  obtain ⟨hf, ht, hr, hn, hw⟩ := readCheckedCoordinate_sound _ _ _ hc
  exact ⟨hf, ht, hr, hn, hw, hq⟩

/-- No additional finite-value failure is introduced after the numerical
coordinate check succeeds. The loaded value is not the nominal rational. -/
theorem readLoadedCoordinate_exists (v : V) (c : CoordinateRecord) (t : SignedDecimal)
    (h : readCheckedCoordinate v = some (c, t)) :
    ∃ q, readLoadedCoordinate v = some ⟨c, t, q⟩ := by
  have hn := (readCheckedCoordinate_sound _ _ _ h).2.2.2.1
  obtain ⟨q, hq⟩ := Execution.Coordinates.toRat_exists_of_finite hn.finite
  exact ⟨q, (readLoadedCoordinate_eq_some _ _).mpr ⟨h, hq⟩⟩

def readLoadedAxis : V → Option (List LoadedCoordinate) := readArray readLoadedCoordinate

theorem readLoadedAxis_eq_some (v : V) (cs : List LoadedCoordinate) :
    readLoadedAxis v = some cs ↔
      ∃ xs, v = .array xs ∧ List.Forall₂
        (fun x c => readCheckedCoordinate x = some (c.declared, c.decimal) ∧
          BinaryFloat.toRat c.declared.expected = some c.loaded) xs cs := by
  simp only [readLoadedAxis, readArray_eq_some, readLoadedCoordinate_eq_some]

theorem readLoadedAxis_positions (xs : List V) (cs : List LoadedCoordinate)
    (h : readLoadedAxis (.array xs) = some cs) :
    xs.length = cs.length ∧ ∀ i hx hc,
      readLoadedCoordinate (xs.get ⟨i, hx⟩) = some (cs.get ⟨i, hc⟩) :=
  readArray_positions readLoadedCoordinate xs cs h

def axisValue (cs : List LoadedCoordinate) (i : Fin cs.length) : Rat := (cs.get i).loaded

def AxisUnique (cs : List LoadedCoordinate) : Prop := Function.Injective (axisValue cs)

instance (cs : List LoadedCoordinate) : Decidable (AxisUnique cs) := by
  unfold AxisUnique Function.Injective
  infer_instance

/-- Every coordinate sharing its loaded rational with another position is
included, not only the later member of a duplicate pair. -/
def coordinateCollisions (cs : List LoadedCoordinate) : Finset (Fin cs.length) :=
  Finset.univ.filter (fun i => ∃ j, i ≠ j ∧ axisValue cs i = axisValue cs j)

theorem mem_coordinateCollisions (cs : List LoadedCoordinate) (i : Fin cs.length) :
    i ∈ coordinateCollisions cs ↔ ∃ j, i ≠ j ∧ axisValue cs i = axisValue cs j := by
  simp [coordinateCollisions]

def collisionPositions (cs : List LoadedCoordinate) : Finset Nat :=
  (coordinateCollisions cs).image Fin.val

theorem mem_collisionPositions (cs : List LoadedCoordinate) (i : Fin cs.length) :
    i.val ∈ collisionPositions cs ↔ ∃ j, i ≠ j ∧ axisValue cs i = axisValue cs j := by
  simp only [collisionPositions, Finset.mem_image, mem_coordinateCollisions]
  constructor
  · rintro ⟨k, hk, he⟩
    have he' : k = i := Fin.ext he
    simpa only [he'] using hk
  · intro hi
    exact ⟨i, hi, rfl⟩

theorem coordinateCollisions_empty_iff (cs : List LoadedCoordinate) :
    coordinateCollisions cs = ∅ ↔ AxisUnique cs := by
  constructor
  · intro h i j he
    by_contra hne
    have hm := (mem_coordinateCollisions cs i).mpr ⟨j, hne, he⟩
    simpa [h] using hm
  · intro h
    apply Finset.ext
    intro i
    constructor
    · intro hi
      obtain ⟨j, hne, he⟩ := (mem_coordinateCollisions cs i).mp hi
      exact False.elim (hne (h he))
    · intro hi
      simp at hi

theorem collisionPositions_bounds (cs : List LoadedCoordinate) (i : Nat)
    (h : i ∈ collisionPositions cs) : i < cs.length := by
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
  exact k.isLt

def makeLoadedGrid (rates decays : List LoadedCoordinate) :
    Option (ExperimentComparisons.ParameterGrid rates.length decays.length) :=
  if h : AxisUnique rates ∧ AxisUnique decays then
    some ⟨axisValue rates, axisValue decays, h.1, h.2⟩
  else none

theorem makeLoadedGrid_exists_iff (rates decays : List LoadedCoordinate) :
    (∃ grid, makeLoadedGrid rates decays = some grid) ↔
      AxisUnique rates ∧ AxisUnique decays := by
  unfold makeLoadedGrid
  split_ifs <;> simp_all

theorem makeLoadedGrid_preserves (rates decays : List LoadedCoordinate)
    (grid : ExperimentComparisons.ParameterGrid rates.length decays.length)
    (h : makeLoadedGrid rates decays = some grid) :
    grid.learningRate = axisValue rates ∧ grid.decay = axisValue decays := by
  unfold makeLoadedGrid at h
  split_ifs at h
  · cases Option.some.inj h
    exact ⟨rfl, rfl⟩

theorem makeLoadedGrid_collision_rejected (rates decays : List LoadedCoordinate)
    (h : coordinateCollisions rates ≠ ∅ ∨ coordinateCollisions decays ≠ ∅) :
    makeLoadedGrid rates decays = none := by
  have hn : ¬(AxisUnique rates ∧ AxisUnique decays) := by
    intro hu
    rcases h with h | h
    · exact h ((coordinateCollisions_empty_iff _).mpr hu.1)
    · exact h ((coordinateCollisions_empty_iff _).mpr hu.2)
  simp [makeLoadedGrid, hn]

/-- A successful projection retains the complete records at their original
positions as well as the grid used by the comparison library. -/
structure LoadedGrid where
  rates : List LoadedCoordinate
  decays : List LoadedCoordinate
  grid : ExperimentComparisons.ParameterGrid rates.length decays.length

def readLoadedGrid (rateSyntax decaySyntax : V) : Option LoadedGrid := do
  let rates ← readLoadedAxis rateSyntax
  let decays ← readLoadedAxis decaySyntax
  let grid ← makeLoadedGrid rates decays
  some ⟨rates, decays, grid⟩

theorem readLoadedGrid_eq_some (rateSyntax decaySyntax : V) (g : LoadedGrid) :
    readLoadedGrid rateSyntax decaySyntax = some g ↔
      readLoadedAxis rateSyntax = some g.rates ∧
      readLoadedAxis decaySyntax = some g.decays ∧
      makeLoadedGrid g.rates g.decays = some g.grid := by
  constructor
  · intro h
    unfold readLoadedGrid at h
    obtain ⟨rates, hr, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨decays, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨grid, hg, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    exact ⟨hr, hd, hg⟩
  · rintro ⟨hr, hd, hg⟩
    simp only [readLoadedGrid, Option.bind_eq_bind, hr, hd, hg, Option.bind_some]

theorem readLoadedGrid_values (rateSyntax decaySyntax : V) (g : LoadedGrid)
    (h : readLoadedGrid rateSyntax decaySyntax = some g) :
    (∀ i, g.grid.learningRate i = (g.rates.get i).loaded) ∧
      (∀ i, g.grid.decay i = (g.decays.get i).loaded) := by
  obtain ⟨hr, hd⟩ := makeLoadedGrid_preserves _ _ _
    ((readLoadedGrid_eq_some _ _ _).mp h).2.2
  exact ⟨fun i => congrFun hr i, fun i => congrFun hd i⟩

end Decode
end AdamW.EmpiricalV2
