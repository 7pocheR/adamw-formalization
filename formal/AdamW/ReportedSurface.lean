import AdamW.ExecutionReported

/-!
# Near-optimal decay choices on a complete table of reported readings

The paper's Sections 4.1–4.2 discuss which weight-decay values are useful across
learning rates. This module states the finite quantitative comparison for a complete
reported surface: one `Execution.Reading` for every learning-rate index and every
decay index (`ReadingTable`). It extracts no figure and contains no evidence value.
That the historical quantity of a cell is admitted by its reading is the separate
per-cell `ReportedHolds` premise, supplied with its `MeasurementMeaning` at
integration. No execution or code/model correspondence predicate is introduced.

Exact tables. For a rational tolerance `ε`, `nearOptimal` is the complete set of
eligible indices whose score is at most `ε` above the score of every eligible index,
itself included; all ties are kept. No minimum is formed: an empty domain gives the
empty set, never a default. Membership is exactly `excessError ≤ ε`
(`mem_nearOptimal_iff_excessError`); at `ε = 0` the set is the existing `minimizers`
(`nearOptimal_zero`); a negative tolerance admits nothing (`nearOptimal_of_neg`).

Readings. An exact table is admitted when every cell's reading admits that cell's
value (`Admitted`). Admitted tables combine cell by cell (`admitted_piecewise`): the
readings alone give a rectangular uncertainty set. They give no probability, no
independence and no historical realizability of any admitted table. `PossiblyNear`
and `RobustlyNear` are the exact endpoint tests. Comparing a decay with itself
compares one uncertain cell with itself; it cancels exactly and leaves `0 ≤ ε`, and
only distinct decays are compared through interval endpoints. A decay passes the
possibility test iff some admitted table makes it near-optimal (`possiblyNear_iff`),
and the robustness test iff every admitted table does (`robustlyNear_iff`).

Every tolerance. `possibleThreshold` and `robustThreshold` are the least tolerances
of the two tests, so membership at every rational tolerance is kept without choosing
one. For each admitted table the excess error of a decay lies between them, and the
tables `favoring` and `disfavoring` that decay attain the two ends.

Declared learning rates. For a fixed decay and a declared set of learning-rate
indices, `possibleCommon` and `robustCommon` are the all-rate tests. The table
favoring the decay serves every row at once, so passing the possibility test at every
declared rate is joint attainability in one admitted table
(`mem_possibleCommon_iff_joint`). For a declared nonempty set, `maxExcess` is the
largest slice excess of a fixed decay: what keeping that decay at every declared rate
loses against choosing the best decay separately at each rate. Over admitted tables
it ranges exactly from `maxPossibleThreshold` to `maxRobustThreshold`, both attained.
Possible choices at separate rates need not share a decay: disjoint possible sets
exclude a common exact minimizer in every admitted table
(`no_common_minimizer_of_disjoint`). An empty declared set makes every all-rate test
hold vacuously (`empty_declared`); a nonempty one gives the empty set at a negative
tolerance (`common_of_neg`).

Joint realization is never part of a definition: `possibleNear` and `possibleCommon`
collect decays each attained by some admitted table. Beyond the fixed-decay statement,
joint attainment of all possible decays at one tolerance is proved separately
(`exists_admitted_realizing_possible`); the realizing table is some admitted table,
not the historical one. Robust sets are in general attained by no table.

No tolerance is preferred, and no qualitative criterion such as hyperparameter
separability is defined here.
-/

namespace AdamW.ReportedSurface

open AdamW.Execution AdamW.ExperimentComparisons

/-! ## Near-optimal indices of an exact score -/

/-- Every eligible index whose score is at most `ε` above the score of every eligible
index, itself included. All ties are kept. No minimum is formed, so an empty domain
gives the empty set and never a default value. -/
def nearOptimal {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) (ε : ℚ) : Finset ι :=
  eligible.filter fun i => ∀ j ∈ eligible, score i ≤ score j + ε

theorem mem_nearOptimal_iff {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) (ε : ℚ)
    (i : ι) :
    i ∈ nearOptimal eligible score ε ↔
      i ∈ eligible ∧ ∀ j ∈ eligible, score i ≤ score j + ε :=
  Finset.mem_filter

theorem nearOptimal_subset {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) (ε : ℚ) :
    nearOptimal eligible score ε ⊆ eligible :=
  Finset.filter_subset _ _

/-- Comparing an index with itself leaves exactly the condition `0 ≤ ε`. -/
theorem nonneg_of_mem_nearOptimal {ι : Type*} {eligible : Finset ι} {score : ι → ℚ}
    {ε : ℚ} {i : ι} (h : i ∈ nearOptimal eligible score ε) : 0 ≤ ε := by
  obtain ⟨hi, hall⟩ := (mem_nearOptimal_iff eligible score ε i).mp h
  have hself := hall i hi
  linarith

/-- A negative tolerance admits no index. -/
theorem nearOptimal_of_neg {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) {ε : ℚ}
    (hε : ε < 0) : nearOptimal eligible score ε = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hi
  have hnonneg := nonneg_of_mem_nearOptimal hi
  linarith

/-- An empty domain has no near-optimal index. -/
theorem nearOptimal_empty {ι : Type*} (score : ι → ℚ) (ε : ℚ) :
    nearOptimal (∅ : Finset ι) score ε = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i hi =>
    Finset.notMem_empty i (nearOptimal_subset ∅ score ε hi)

/-- At tolerance zero the near-optimal set is the existing minimizer set, every tie
included. -/
theorem nearOptimal_zero {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) :
    nearOptimal eligible score 0 = minimizers eligible score := by
  ext i
  rw [mem_nearOptimal_iff, mem_minimizers_iff]
  constructor
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun j hj => by linarith [hall j hj]⟩
  · rintro ⟨hi, hall⟩
    exact ⟨hi, fun j hj => by linarith [hall j hj]⟩

theorem nearOptimal_mono {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) {ε ε' : ℚ}
    (h : ε ≤ ε') : nearOptimal eligible score ε ⊆ nearOptimal eligible score ε' := by
  intro i hi
  obtain ⟨hmem, hall⟩ := (mem_nearOptimal_iff eligible score ε i).mp hi
  exact (mem_nearOptimal_iff eligible score ε' i).mpr
    ⟨hmem, fun j hj => by linarith [hall j hj]⟩

theorem minimizers_subset_nearOptimal {ι : Type*} (eligible : Finset ι) (score : ι → ℚ)
    {ε : ℚ} (hε : 0 ≤ ε) : minimizers eligible score ⊆ nearOptimal eligible score ε := by
  rw [← nearOptimal_zero]
  exact nearOptimal_mono eligible score hε

/-- For an eligible index of a nonempty domain, membership is exactly an excess error
of at most `ε`. -/
theorem mem_nearOptimal_iff_excessError {ι : Type*} (eligible : Finset ι)
    (score : ι → ℚ) (h : eligible.Nonempty) (ε : ℚ) {i : ι} (hi : i ∈ eligible) :
    i ∈ nearOptimal eligible score ε ↔ excessError eligible score h i ≤ ε := by
  rw [mem_nearOptimal_iff, excessError]
  constructor
  · rintro ⟨-, hall⟩
    obtain ⟨j, hj, hjmin⟩ := minimum_attained eligible score h
    have hcompare := hall j hj
    linarith
  · intro hle
    refine ⟨hi, fun j hj => ?_⟩
    have hmin := minimum_le eligible score h hj
    linarith

/-- Membership as an excess-error bound. The domain is nonempty because it contains
the index, so no default minimum is ever used. -/
theorem mem_nearOptimal_iff_exists_excessError {ι : Type*} (eligible : Finset ι)
    (score : ι → ℚ) (ε : ℚ) (i : ι) :
    i ∈ nearOptimal eligible score ε ↔
      ∃ hi : i ∈ eligible, excessError eligible score ⟨i, hi⟩ i ≤ ε := by
  constructor
  · intro hmem
    have hi := ((mem_nearOptimal_iff eligible score ε i).mp hmem).1
    exact ⟨hi, (mem_nearOptimal_iff_excessError eligible score ⟨i, hi⟩ ε hi).mp hmem⟩
  · rintro ⟨hi, hle⟩
    exact (mem_nearOptimal_iff_excessError eligible score ⟨i, hi⟩ ε hi).mpr hle

/-- Given the minimum value of the domain, membership compares with that value. -/
theorem mem_nearOptimal_iff_minimumValue {ι : Type*} (eligible : Finset ι)
    (score : ι → ℚ) (ε : ℚ) {m : ℚ} (hm : minimumValue eligible score = some m) (i : ι) :
    i ∈ nearOptimal eligible score ε ↔ i ∈ eligible ∧ score i ≤ m + ε := by
  obtain ⟨j, hj, hjm⟩ := (minimumValue_eq_some_iff eligible score m).mp hm
  rw [mem_nearOptimal_iff]
  constructor
  · rintro ⟨hi, hall⟩
    have hcompare := hall j hj.1
    exact ⟨hi, by linarith⟩
  · rintro ⟨hi, hle⟩
    refine ⟨hi, fun k hk => ?_⟩
    have hmin := hj.2 k hk
    linarith

/-- A nonempty domain has a near-optimal index at every nonnegative tolerance. -/
theorem nearOptimal_nonempty {ι : Type*} (eligible : Finset ι) (score : ι → ℚ) {ε : ℚ}
    (hε : 0 ≤ ε) (h : eligible.Nonempty) : (nearOptimal eligible score ε).Nonempty := by
  obtain ⟨i, hi⟩ := (minimizers_nonempty_iff eligible score).mpr h
  exact ⟨i, minimizers_subset_nearOptimal eligible score hε hi⟩

/-! ## Complete tables -/

/-- One reading for every learning-rate index and every decay index. -/
abbrev ReadingTable (rates decays : ℕ) : Type := Fin rates → Fin decays → Reading

/-- One exact value for every learning-rate index and every decay index. -/
abbrev ScoreTable (rates decays : ℕ) : Type := Fin rates → Fin decays → ℚ

/-- The reading of every cell admits the value of the same cell. An admitted table is
a candidate for the exact quantities; constructing one asserts nothing historical. -/
def Admitted {rates decays : ℕ} (table : ReadingTable rates decays)
    (score : ScoreTable rates decays) : Prop :=
  ∀ a d, (table a d).Admits (score a d)

instance {rates decays : ℕ} (table : ReadingTable rates decays)
    (score : ScoreTable rates decays) : Decidable (Admitted table score) :=
  inferInstanceAs (Decidable (∀ a d, (table a d).Admits (score a d)))

/-- Admitted tables combine cell by cell: each reading constrains its own cell only,
so the admitted tables form the product of the cell intervals. -/
theorem admitted_piecewise {rates decays : ℕ} {table : ReadingTable rates decays}
    {first second : ScoreTable rates decays} (hfirst : Admitted table first)
    (hsecond : Admitted table second) (cells : Finset (Fin rates × Fin decays)) :
    Admitted table (fun a d => if (a, d) ∈ cells then first a d else second a d) := by
  intro a d
  show (table a d).Admits (if (a, d) ∈ cells then first a d else second a d)
  split_ifs
  · exact hfirst a d
  · exact hsecond a d

/-! ## Slices of an exact table -/

/-- Decays near-optimal at learning-rate index `a` among all declared decays. -/
def sliceNear {rates decays : ℕ} (score : ScoreTable rates decays) (a : Fin rates)
    (ε : ℚ) : Finset (Fin decays) :=
  nearOptimal Finset.univ (score a) ε

theorem mem_sliceNear_iff {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    d ∈ sliceNear score a ε ↔ ∀ e, score a d ≤ score a e + ε := by
  rw [sliceNear, mem_nearOptimal_iff]
  exact ⟨fun h e => h.2 e (Finset.mem_univ e),
    fun h => ⟨Finset.mem_univ d, fun e _ => h e⟩⟩

/-- At tolerance zero the slice set is the existing slice minimizer set. -/
theorem sliceNear_zero {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) : sliceNear score a 0 = minimizers Finset.univ (score a) :=
  nearOptimal_zero _ _

/-- Excess error of decay `d` at learning-rate index `a` over the best declared decay
there. The decay itself makes the domain nonempty. -/
def excessAt {rates decays : ℕ} (score : ScoreTable rates decays) (a : Fin rates)
    (d : Fin decays) : ℚ :=
  excessError Finset.univ (score a) ⟨d, Finset.mem_univ d⟩ d

theorem mem_sliceNear_iff_excessAt {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    d ∈ sliceNear score a ε ↔ excessAt score a d ≤ ε :=
  mem_nearOptimal_iff_excessError Finset.univ (score a) ⟨d, Finset.mem_univ d⟩ ε
    (Finset.mem_univ d)

theorem excessAt_nonneg {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) (d : Fin decays) : 0 ≤ excessAt score a d :=
  excessError_nonneg _ _ _ (Finset.mem_univ d)

theorem excessAt_eq_zero_iff {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) (d : Fin decays) :
    excessAt score a d = 0 ↔ d ∈ minimizers Finset.univ (score a) :=
  excessError_eq_zero_iff _ _ _ (Finset.mem_univ d)

/-- With at least one decay, every slice has a near-optimal decay at every nonnegative
tolerance. -/
theorem sliceNear_nonempty {rates decays : ℕ} (score : ScoreTable rates decays)
    (a : Fin rates) {ε : ℚ} (hε : 0 ≤ ε) (hdecays : 0 < decays) :
    (sliceNear score a ε).Nonempty :=
  nearOptimal_nonempty Finset.univ (score a) hε ⟨⟨0, hdecays⟩, Finset.mem_univ _⟩

/-! ## Exact endpoint tests -/

/-- Possibility test for decay `d` at learning-rate index `a`. The comparison of `d`
with itself compares one uncertain cell with itself, cancels exactly and leaves
`0 ≤ ε`. Every other decay `e` is compared through the lower end at `d` and the
upper end at `e`. -/
def PossiblyNear {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates)
    (ε : ℚ) (d : Fin decays) : Prop :=
  0 ≤ ε ∧ ∀ e, e ≠ d → (table a d).lower ≤ (table a e).upper + ε

instance {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates) (ε : ℚ)
    (d : Fin decays) : Decidable (PossiblyNear table a ε d) :=
  inferInstanceAs
    (Decidable (0 ≤ ε ∧ ∀ e, e ≠ d → (table a d).lower ≤ (table a e).upper + ε))

/-- Robustness test for decay `d` at learning-rate index `a`. The self-comparison
cancels as in `PossiblyNear`; every other decay `e` is compared through the upper end
at `d` and the lower end at `e`. -/
def RobustlyNear {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates)
    (ε : ℚ) (d : Fin decays) : Prop :=
  0 ≤ ε ∧ ∀ e, e ≠ d → (table a d).upper ≤ (table a e).lower + ε

instance {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates) (ε : ℚ)
    (d : Fin decays) : Decidable (RobustlyNear table a ε d) :=
  inferInstanceAs
    (Decidable (0 ≤ ε ∧ ∀ e, e ≠ d → (table a d).upper ≤ (table a e).lower + ε))

/-- Every decay that passes the possibility test at `a`. -/
def possibleNear {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates)
    (ε : ℚ) : Finset (Fin decays) :=
  Finset.univ.filter (PossiblyNear table a ε)

/-- Every decay that passes the robustness test at `a`. -/
def robustNear {rates decays : ℕ} (table : ReadingTable rates decays) (a : Fin rates)
    (ε : ℚ) : Finset (Fin decays) :=
  Finset.univ.filter (RobustlyNear table a ε)

theorem mem_possibleNear_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    d ∈ possibleNear table a ε ↔ PossiblyNear table a ε d := by
  rw [possibleNear, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ d, h⟩⟩

theorem mem_robustNear_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    d ∈ robustNear table a ε ↔ RobustlyNear table a ε d := by
  rw [robustNear, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ d, h⟩⟩

/-- The admitted table that favors decay `d` in every row: the lower end at `d` and
the upper end at every other decay. -/
def favoring {rates decays : ℕ} (table : ReadingTable rates decays) (d : Fin decays)
    (a : Fin rates) (e : Fin decays) : ℚ :=
  if e = d then (table a e).lower else (table a e).upper

/-- The admitted table that disfavors decay `d` in every row: the upper end at `d`
and the lower end at every other decay. -/
def disfavoring {rates decays : ℕ} (table : ReadingTable rates decays) (d : Fin decays)
    (a : Fin rates) (e : Fin decays) : ℚ :=
  if e = d then (table a e).upper else (table a e).lower

theorem favoring_self {rates decays : ℕ} (table : ReadingTable rates decays)
    (d : Fin decays) (a : Fin rates) : favoring table d a d = (table a d).lower := by
  simp [favoring]

theorem favoring_of_ne {rates decays : ℕ} (table : ReadingTable rates decays)
    {d e : Fin decays} (h : e ≠ d) (a : Fin rates) :
    favoring table d a e = (table a e).upper := by
  simp [favoring, h]

theorem disfavoring_self {rates decays : ℕ} (table : ReadingTable rates decays)
    (d : Fin decays) (a : Fin rates) : disfavoring table d a d = (table a d).upper := by
  simp [disfavoring]

theorem disfavoring_of_ne {rates decays : ℕ} (table : ReadingTable rates decays)
    {d e : Fin decays} (h : e ≠ d) (a : Fin rates) :
    disfavoring table d a e = (table a e).lower := by
  simp [disfavoring, h]

theorem admitted_favoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (d : Fin decays) : Admitted table (favoring table d) := by
  intro a e
  unfold favoring
  split_ifs
  · exact ⟨le_rfl, (table a e).lower_le_upper⟩
  · exact ⟨(table a e).lower_le_upper, le_rfl⟩

theorem admitted_disfavoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (d : Fin decays) : Admitted table (disfavoring table d) := by
  intro a e
  unfold disfavoring
  split_ifs
  · exact ⟨(table a e).lower_le_upper, le_rfl⟩
  · exact ⟨le_rfl, (table a e).lower_le_upper⟩

/-- A decay that passes the possibility test at `a` is near-optimal there in the table
favoring it. -/
theorem favoring_mem_sliceNear {rates decays : ℕ} {table : ReadingTable rates decays}
    {a : Fin rates} {ε : ℚ} {d : Fin decays} (h : PossiblyNear table a ε d) :
    d ∈ sliceNear (favoring table d) a ε := by
  obtain ⟨hε, hothers⟩ := h
  rw [mem_sliceNear_iff]
  intro e
  by_cases he : e = d
  · rw [he]
    linarith
  · rw [favoring_self table d a, favoring_of_ne table he a]
    exact hothers e he

/-- A decay that is near-optimal at `a` in the table disfavoring it passes the
robustness test there. -/
theorem robustlyNear_of_disfavoring {rates decays : ℕ} {table : ReadingTable rates decays}
    {a : Fin rates} {ε : ℚ} {d : Fin decays} (h : d ∈ sliceNear (disfavoring table d) a ε) :
    RobustlyNear table a ε d := by
  rw [mem_sliceNear_iff] at h
  refine ⟨?_, fun e he => ?_⟩
  · have hself := h d
    linarith
  · have hother := h e
    rw [disfavoring_self table d a, disfavoring_of_ne table he a] at hother
    exact hother

/-- Possibility is exactly existence of a complete admitted table in which the decay
is near-optimal at `a`. -/
theorem possiblyNear_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    PossiblyNear table a ε d ↔
      ∃ score : ScoreTable rates decays, Admitted table score ∧ d ∈ sliceNear score a ε := by
  constructor
  · intro h
    exact ⟨favoring table d, admitted_favoring table d, favoring_mem_sliceNear h⟩
  · rintro ⟨score, hadm, hd⟩
    rw [mem_sliceNear_iff] at hd
    refine ⟨?_, fun e he => ?_⟩
    · have hself := hd d
      linarith
    · have hcompare := hd e
      have hlow := (hadm a d).1
      have hup := (hadm a e).2
      linarith

/-- Robustness is exactly near-optimality at `a` in every complete admitted table. -/
theorem robustlyNear_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    RobustlyNear table a ε d ↔
      ∀ score : ScoreTable rates decays, Admitted table score → d ∈ sliceNear score a ε := by
  constructor
  · rintro ⟨hε, hothers⟩ score hadm
    rw [mem_sliceNear_iff]
    intro e
    by_cases he : e = d
    · rw [he]
      linarith
    · have hcompare := hothers e he
      have hup := (hadm a d).2
      have hlow := (hadm a e).1
      linarith
  · intro h
    exact robustlyNear_of_disfavoring (h (disfavoring table d) (admitted_disfavoring table d))

theorem possiblyNear_of_robustlyNear {rates decays : ℕ} {table : ReadingTable rates decays}
    {a : Fin rates} {ε : ℚ} {d : Fin decays} (h : RobustlyNear table a ε d) :
    PossiblyNear table a ε d := by
  obtain ⟨hε, hothers⟩ := h
  refine ⟨hε, fun e he => ?_⟩
  have hcompare := hothers e he
  have hd := (table a d).lower_le_upper
  have he' := (table a e).lower_le_upper
  linarith

theorem robustNear_subset_possibleNear {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) : robustNear table a ε ⊆ possibleNear table a ε := by
  intro d hd
  rw [mem_robustNear_iff] at hd
  rw [mem_possibleNear_iff]
  exact possiblyNear_of_robustlyNear hd

/-- Every admitted table lies between the two tests at every tolerance. -/
theorem robustNear_subset_sliceNear {rates decays : ℕ} {table : ReadingTable rates decays}
    {score : ScoreTable rates decays} (hadm : Admitted table score) (a : Fin rates) (ε : ℚ) :
    robustNear table a ε ⊆ sliceNear score a ε := by
  intro d hd
  exact (robustlyNear_iff table a ε d).mp ((mem_robustNear_iff table a ε d).mp hd) score hadm

theorem sliceNear_subset_possibleNear {rates decays : ℕ} {table : ReadingTable rates decays}
    {score : ScoreTable rates decays} (hadm : Admitted table score) (a : Fin rates) (ε : ℚ) :
    sliceNear score a ε ⊆ possibleNear table a ε := by
  intro d hd
  exact (mem_possibleNear_iff table a ε d).mpr
    ((possiblyNear_iff table a ε d).mpr ⟨score, hadm, hd⟩)

theorem possibleNear_of_neg {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) {ε : ℚ} (hε : ε < 0) : possibleNear table a ε = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  have hnonneg := ((mem_possibleNear_iff table a ε d).mp hd).1
  linarith

theorem robustNear_of_neg {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) {ε : ℚ} (hε : ε < 0) : robustNear table a ε = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  have hnonneg := ((mem_robustNear_iff table a ε d).mp hd).1
  linarith

/-- Without decays every slice set is empty, and the slice has no minimum value
rather than a default one. -/
theorem no_decays {rates : ℕ} (table : ReadingTable rates 0) (score : ScoreTable rates 0)
    (a : Fin rates) (ε : ℚ) :
    sliceNear score a ε = ∅ ∧ possibleNear table a ε = ∅ ∧ robustNear table a ε = ∅ ∧
      minimumValue Finset.univ (score a) = none :=
  ⟨Finset.eq_empty_of_forall_notMem fun d => d.elim0,
    Finset.eq_empty_of_forall_notMem fun d => d.elim0,
    Finset.eq_empty_of_forall_notMem fun d => d.elim0,
    (minimumValue_eq_none_iff _ _).mpr (Finset.eq_empty_of_forall_notMem fun d => d.elim0)⟩

/-! ## Least tolerances of the two tests -/

/-- The least tolerance at which `d` passes the possibility test at `a`: the largest
term over all declared decays, where the term of `d` itself is the exactly cancelled
self-comparison `0` and every other decay contributes lower end at `d` minus its own
upper end. The decay `d` makes the domain nonempty; no default value is used. -/
def possibleThreshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) : ℚ :=
  (Finset.univ : Finset (Fin decays)).sup' ⟨d, Finset.mem_univ d⟩ fun e =>
    if e = d then 0 else (table a d).lower - (table a e).upper

/-- The least tolerance at which `d` passes the robustness test at `a`, built as
`possibleThreshold` from the upper end at `d` and the lower ends of other decays. -/
def robustThreshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) : ℚ :=
  (Finset.univ : Finset (Fin decays)).sup' ⟨d, Finset.mem_univ d⟩ fun e =>
    if e = d then 0 else (table a d).upper - (table a e).lower

theorem possiblyNear_iff_threshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    PossiblyNear table a ε d ↔ possibleThreshold table a d ≤ ε := by
  constructor
  · rintro ⟨hε, hothers⟩
    apply Finset.sup'_le
    intro e _
    show (if e = d then (0 : ℚ) else (table a d).lower - (table a e).upper) ≤ ε
    by_cases he : e = d
    · rw [ite_eq_left he]
      exact hε
    · rw [ite_eq_right he]
      have hcompare := hothers e he
      linarith
  · intro h
    have hall := (Finset.sup'_le_iff _ _).mp h
    refine ⟨?_, fun e he => ?_⟩
    · have hself : (if d = d then (0 : ℚ) else (table a d).lower - (table a d).upper) ≤ ε :=
        hall d (Finset.mem_univ d)
      rw [ite_eq_left rfl] at hself
      exact hself
    · have hother : (if e = d then (0 : ℚ) else (table a d).lower - (table a e).upper) ≤ ε :=
        hall e (Finset.mem_univ e)
      rw [ite_eq_right he] at hother
      linarith

theorem robustlyNear_iff_threshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (ε : ℚ) (d : Fin decays) :
    RobustlyNear table a ε d ↔ robustThreshold table a d ≤ ε := by
  constructor
  · rintro ⟨hε, hothers⟩
    apply Finset.sup'_le
    intro e _
    show (if e = d then (0 : ℚ) else (table a d).upper - (table a e).lower) ≤ ε
    by_cases he : e = d
    · rw [ite_eq_left he]
      exact hε
    · rw [ite_eq_right he]
      have hcompare := hothers e he
      linarith
  · intro h
    have hall := (Finset.sup'_le_iff _ _).mp h
    refine ⟨?_, fun e he => ?_⟩
    · have hself : (if d = d then (0 : ℚ) else (table a d).upper - (table a d).lower) ≤ ε :=
        hall d (Finset.mem_univ d)
      rw [ite_eq_left rfl] at hself
      exact hself
    · have hother : (if e = d then (0 : ℚ) else (table a d).upper - (table a e).lower) ≤ ε :=
        hall e (Finset.mem_univ e)
      rw [ite_eq_right he] at hother
      linarith

theorem possibleThreshold_nonneg {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) : 0 ≤ possibleThreshold table a d :=
  ((possiblyNear_iff_threshold table a _ d).mpr le_rfl).1

theorem robustThreshold_nonneg {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) : 0 ≤ robustThreshold table a d :=
  ((robustlyNear_iff_threshold table a _ d).mpr le_rfl).1

theorem possibleThreshold_le_robustThreshold {rates decays : ℕ}
    (table : ReadingTable rates decays) (a : Fin rates) (d : Fin decays) :
    possibleThreshold table a d ≤ robustThreshold table a d := by
  rw [← possiblyNear_iff_threshold]
  exact possiblyNear_of_robustlyNear ((robustlyNear_iff_threshold table a _ d).mpr le_rfl)

theorem possibleNear_mono {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) {ε ε' : ℚ} (h : ε ≤ ε') :
    possibleNear table a ε ⊆ possibleNear table a ε' := by
  intro d hd
  rw [mem_possibleNear_iff, possiblyNear_iff_threshold] at hd ⊢
  exact hd.trans h

theorem robustNear_mono {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) {ε ε' : ℚ} (h : ε ≤ ε') :
    robustNear table a ε ⊆ robustNear table a ε' := by
  intro d hd
  rw [mem_robustNear_iff, robustlyNear_iff_threshold] at hd ⊢
  exact hd.trans h

/-- In every admitted table the excess error of `d` at `a` is at least the possibility
threshold. -/
theorem possibleThreshold_le_excessAt {rates decays : ℕ} {table : ReadingTable rates decays}
    {score : ScoreTable rates decays} (hadm : Admitted table score) (a : Fin rates)
    (d : Fin decays) : possibleThreshold table a d ≤ excessAt score a d := by
  rw [← possiblyNear_iff_threshold, possiblyNear_iff]
  exact ⟨score, hadm, (mem_sliceNear_iff_excessAt score a _ d).mpr le_rfl⟩

/-- In every admitted table the excess error of `d` at `a` is at most the robustness
threshold. -/
theorem excessAt_le_robustThreshold {rates decays : ℕ} {table : ReadingTable rates decays}
    {score : ScoreTable rates decays} (hadm : Admitted table score) (a : Fin rates)
    (d : Fin decays) : excessAt score a d ≤ robustThreshold table a d := by
  rw [← mem_sliceNear_iff_excessAt]
  exact (robustlyNear_iff table a _ d).mp
    ((robustlyNear_iff_threshold table a _ d).mpr le_rfl) score hadm

/-- The table favoring `d` attains the possibility threshold as its excess error. -/
theorem excessAt_favoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) :
    excessAt (favoring table d) a d = possibleThreshold table a d := by
  apply le_antisymm
  · rw [← mem_sliceNear_iff_excessAt]
    exact favoring_mem_sliceNear ((possiblyNear_iff_threshold table a _ d).mpr le_rfl)
  · exact possibleThreshold_le_excessAt (admitted_favoring table d) a d

/-- The table disfavoring `d` attains the robustness threshold as its excess error. -/
theorem excessAt_disfavoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (a : Fin rates) (d : Fin decays) :
    excessAt (disfavoring table d) a d = robustThreshold table a d := by
  apply le_antisymm
  · exact excessAt_le_robustThreshold (admitted_disfavoring table d) a d
  · rw [← robustlyNear_iff_threshold]
    exact robustlyNear_of_disfavoring
      ((mem_sliceNear_iff_excessAt (disfavoring table d) a _ d).mpr le_rfl)

/-! ## A fixed decay at every declared learning rate -/

/-- Decays near-optimal at every declared learning-rate index in one exact table. An
empty declared set admits every decay vacuously (`empty_declared`). -/
def commonNear {rates decays : ℕ} (score : ScoreTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) : Finset (Fin decays) :=
  Finset.univ.filter fun d => ∀ a ∈ declared, d ∈ sliceNear score a ε

/-- Decays passing the possibility test at every declared learning-rate index. -/
def possibleCommon {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) : Finset (Fin decays) :=
  Finset.univ.filter fun d => ∀ a ∈ declared, PossiblyNear table a ε d

/-- Decays passing the robustness test at every declared learning-rate index. -/
def robustCommon {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) : Finset (Fin decays) :=
  Finset.univ.filter fun d => ∀ a ∈ declared, RobustlyNear table a ε d

theorem mem_commonNear_iff {rates decays : ℕ} (score : ScoreTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) (d : Fin decays) :
    d ∈ commonNear score declared ε ↔ ∀ a ∈ declared, d ∈ sliceNear score a ε := by
  rw [commonNear, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ d, h⟩⟩

theorem mem_possibleCommon_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) (d : Fin decays) :
    d ∈ possibleCommon table declared ε ↔ ∀ a ∈ declared, PossiblyNear table a ε d := by
  rw [possibleCommon, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ d, h⟩⟩

theorem mem_robustCommon_iff {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) (d : Fin decays) :
    d ∈ robustCommon table declared ε ↔ ∀ a ∈ declared, RobustlyNear table a ε d := by
  rw [robustCommon, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ d, h⟩⟩

/-- At tolerance zero a common near-optimal decay is an existing slice minimizer at
every declared rate, all ties included. -/
theorem mem_commonNear_zero_iff {rates decays : ℕ} (score : ScoreTable rates decays)
    (declared : Finset (Fin rates)) (d : Fin decays) :
    d ∈ commonNear score declared 0 ↔
      ∀ a ∈ declared, d ∈ minimizers Finset.univ (score a) := by
  rw [mem_commonNear_iff]
  constructor
  · intro h a ha
    have hmem := h a ha
    rwa [sliceNear_zero score a] at hmem
  · intro h a ha
    rw [sliceNear_zero score a]
    exact h a ha

/-- Joint attainability for a fixed decay: it passes the possibility test at every
declared rate iff one complete admitted table makes it near-optimal at all of them
simultaneously. The table favoring the decay serves every row at once. -/
theorem mem_possibleCommon_iff_joint {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) (d : Fin decays) :
    d ∈ possibleCommon table declared ε ↔
      ∃ score : ScoreTable rates decays, Admitted table score ∧
        d ∈ commonNear score declared ε := by
  rw [mem_possibleCommon_iff]
  constructor
  · intro h
    refine ⟨favoring table d, admitted_favoring table d, ?_⟩
    rw [mem_commonNear_iff]
    intro a ha
    exact favoring_mem_sliceNear (h a ha)
  · rintro ⟨score, hadm, hd⟩ a ha
    exact (possiblyNear_iff table a ε d).mpr
      ⟨score, hadm, (mem_commonNear_iff score declared ε d).mp hd a ha⟩

/-- A fixed decay passes the robustness test at every declared rate iff every complete
admitted table makes it near-optimal at all of them. -/
theorem mem_robustCommon_iff_all {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) (d : Fin decays) :
    d ∈ robustCommon table declared ε ↔
      ∀ score : ScoreTable rates decays, Admitted table score →
        d ∈ commonNear score declared ε := by
  rw [mem_robustCommon_iff]
  constructor
  · intro h score hadm
    rw [mem_commonNear_iff]
    intro a ha
    exact (robustlyNear_iff table a ε d).mp (h a ha) score hadm
  · intro h a ha
    exact (robustlyNear_iff table a ε d).mpr fun score hadm =>
      (mem_commonNear_iff score declared ε d).mp (h score hadm) a ha

/-- Two declared rates with disjoint possible sets leave no decay near-optimal at both
in any admitted table. -/
theorem commonNear_eq_empty_of_disjoint {rates decays : ℕ}
    {table : ReadingTable rates decays} {score : ScoreTable rates decays}
    (hadm : Admitted table score) {declared : Finset (Fin rates)} {ε : ℚ} {a b : Fin rates}
    (ha : a ∈ declared) (hb : b ∈ declared)
    (hdisjoint : Disjoint (possibleNear table a ε) (possibleNear table b ε)) :
    commonNear score declared ε = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro d hd
  have hall := (mem_commonNear_iff score declared ε d).mp hd
  exact Finset.disjoint_left.mp hdisjoint
    (sliceNear_subset_possibleNear hadm a ε (hall a ha))
    (sliceNear_subset_possibleNear hadm b ε (hall b hb))

/-- Disjoint possible optima at two declared rates exclude a common exact minimizer in
every admitted table. -/
theorem no_common_minimizer_of_disjoint {rates decays : ℕ}
    {table : ReadingTable rates decays} {score : ScoreTable rates decays}
    (hadm : Admitted table score) {declared : Finset (Fin rates)} {a b : Fin rates}
    (ha : a ∈ declared) (hb : b ∈ declared)
    (hdisjoint : Disjoint (possibleNear table a 0) (possibleNear table b 0)) :
    ¬ ∃ d, ∀ c ∈ declared, d ∈ minimizers Finset.univ (score c) := by
  rintro ⟨d, hd⟩
  have hmem : d ∈ commonNear score declared 0 :=
    (mem_commonNear_zero_iff score declared d).mpr hd
  rw [commonNear_eq_empty_of_disjoint hadm ha hb hdisjoint] at hmem
  exact Finset.notMem_empty d hmem

/-- Without declared rates every decay passes every all-rate test vacuously, at every
tolerance, negative ones included. All-rate statements need a nonempty declared set. -/
theorem empty_declared {rates decays : ℕ} (table : ReadingTable rates decays)
    (score : ScoreTable rates decays) (ε : ℚ) :
    commonNear score ∅ ε = Finset.univ ∧ possibleCommon table ∅ ε = Finset.univ ∧
      robustCommon table ∅ ε = Finset.univ := by
  refine ⟨Finset.eq_univ_of_forall fun d => ?_, Finset.eq_univ_of_forall fun d => ?_,
    Finset.eq_univ_of_forall fun d => ?_⟩
  · exact (mem_commonNear_iff score ∅ ε d).mpr fun a ha =>
      absurd ha (Finset.notMem_empty a)
  · exact (mem_possibleCommon_iff table ∅ ε d).mpr fun a ha =>
      absurd ha (Finset.notMem_empty a)
  · exact (mem_robustCommon_iff table ∅ ε d).mpr fun a ha =>
      absurd ha (Finset.notMem_empty a)

/-- With a nonempty declared set, a negative tolerance leaves every all-rate set empty. -/
theorem common_of_neg {rates decays : ℕ} (table : ReadingTable rates decays)
    (score : ScoreTable rates decays) {declared : Finset (Fin rates)}
    (hdeclared : declared.Nonempty) {ε : ℚ} (hε : ε < 0) :
    commonNear score declared ε = ∅ ∧ possibleCommon table declared ε = ∅ ∧
      robustCommon table declared ε = ∅ := by
  obtain ⟨a, ha⟩ := hdeclared
  refine ⟨Finset.eq_empty_of_forall_notMem fun d hd => ?_,
    Finset.eq_empty_of_forall_notMem fun d hd => ?_,
    Finset.eq_empty_of_forall_notMem fun d hd => ?_⟩
  · have hself := (mem_sliceNear_iff score a ε d).mp
      ((mem_commonNear_iff score declared ε d).mp hd a ha) d
    linarith
  · have hnonneg := ((mem_possibleCommon_iff table declared ε d).mp hd a ha).1
    linarith
  · have hnonneg := ((mem_robustCommon_iff table declared ε d).mp hd a ha).1
    linarith

/-! ## Largest loss of a fixed decay over the declared learning rates -/

/-- Largest slice excess of the fixed decay `d` over a declared nonempty set of
learning-rate indices: what keeping `d` at every declared rate loses against choosing
the best decay separately at each. There is no value for an empty set. -/
def maxExcess {rates decays : ℕ} (score : ScoreTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (d : Fin decays) : ℚ :=
  declared.sup' hdeclared fun a => excessAt score a d

/-- Largest possibility threshold of `d` over a declared nonempty set of rates. -/
def maxPossibleThreshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (d : Fin decays) : ℚ :=
  declared.sup' hdeclared fun a => possibleThreshold table a d

/-- Largest robustness threshold of `d` over a declared nonempty set of rates. -/
def maxRobustThreshold {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (d : Fin decays) : ℚ :=
  declared.sup' hdeclared fun a => robustThreshold table a d

theorem mem_commonNear_iff_maxExcess {rates decays : ℕ} (score : ScoreTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (ε : ℚ)
    (d : Fin decays) :
    d ∈ commonNear score declared ε ↔ maxExcess score declared hdeclared d ≤ ε := by
  rw [mem_commonNear_iff, maxExcess, Finset.sup'_le_iff]
  constructor
  · intro h a ha
    exact (mem_sliceNear_iff_excessAt score a ε d).mp (h a ha)
  · intro h a ha
    exact (mem_sliceNear_iff_excessAt score a ε d).mpr (h a ha)

theorem mem_possibleCommon_iff_max {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (ε : ℚ)
    (d : Fin decays) :
    d ∈ possibleCommon table declared ε ↔
      maxPossibleThreshold table declared hdeclared d ≤ ε := by
  rw [mem_possibleCommon_iff, maxPossibleThreshold, Finset.sup'_le_iff]
  constructor
  · intro h a ha
    exact (possiblyNear_iff_threshold table a ε d).mp (h a ha)
  · intro h a ha
    exact (possiblyNear_iff_threshold table a ε d).mpr (h a ha)

theorem mem_robustCommon_iff_max {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (ε : ℚ)
    (d : Fin decays) :
    d ∈ robustCommon table declared ε ↔
      maxRobustThreshold table declared hdeclared d ≤ ε := by
  rw [mem_robustCommon_iff, maxRobustThreshold, Finset.sup'_le_iff]
  constructor
  · intro h a ha
    exact (robustlyNear_iff_threshold table a ε d).mp (h a ha)
  · intro h a ha
    exact (robustlyNear_iff_threshold table a ε d).mpr (h a ha)

/-- In every admitted table the largest loss of `d` is at least the largest
possibility threshold. -/
theorem maxPossibleThreshold_le_maxExcess {rates decays : ℕ}
    {table : ReadingTable rates decays} {score : ScoreTable rates decays}
    (hadm : Admitted table score) (declared : Finset (Fin rates))
    (hdeclared : declared.Nonempty) (d : Fin decays) :
    maxPossibleThreshold table declared hdeclared d ≤ maxExcess score declared hdeclared d := by
  rw [maxPossibleThreshold, Finset.sup'_le_iff]
  intro a ha
  exact (possibleThreshold_le_excessAt hadm a d).trans
    (Finset.le_sup' (fun c => excessAt score c d) ha)

/-- In every admitted table the largest loss of `d` is at most the largest robustness
threshold. -/
theorem maxExcess_le_maxRobustThreshold {rates decays : ℕ}
    {table : ReadingTable rates decays} {score : ScoreTable rates decays}
    (hadm : Admitted table score) (declared : Finset (Fin rates))
    (hdeclared : declared.Nonempty) (d : Fin decays) :
    maxExcess score declared hdeclared d ≤ maxRobustThreshold table declared hdeclared d := by
  rw [maxExcess, Finset.sup'_le_iff]
  intro a ha
  exact (excessAt_le_robustThreshold hadm a d).trans
    (Finset.le_sup' (fun c => robustThreshold table c d) ha)

/-- One table, favoring `d` in every row, attains the lower bound at all declared rates
simultaneously. -/
theorem maxExcess_favoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (d : Fin decays) :
    maxExcess (favoring table d) declared hdeclared d =
      maxPossibleThreshold table declared hdeclared d := by
  have hrows : (fun a => excessAt (favoring table d) a d) =
      fun a => possibleThreshold table a d :=
    funext fun a => excessAt_favoring table a d
  show declared.sup' hdeclared (fun a => excessAt (favoring table d) a d) =
    declared.sup' hdeclared (fun a => possibleThreshold table a d)
  rw [hrows]

/-- One table, disfavoring `d` in every row, attains the upper bound at all declared
rates simultaneously. -/
theorem maxExcess_disfavoring {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (hdeclared : declared.Nonempty) (d : Fin decays) :
    maxExcess (disfavoring table d) declared hdeclared d =
      maxRobustThreshold table declared hdeclared d := by
  have hrows : (fun a => excessAt (disfavoring table d) a d) =
      fun a => robustThreshold table a d :=
    funext fun a => excessAt_disfavoring table a d
  show declared.sup' hdeclared (fun a => excessAt (disfavoring table d) a d) =
    declared.sup' hdeclared (fun a => robustThreshold table a d)
  rw [hrows]

/-- Exact comparison of two complete tables, each with a declared nonempty rate set and
a fixed decay: in every pair of admitted tables, keeping the first decay loses strictly
less than keeping the second iff the largest robustness threshold of the first is below
the largest possibility threshold of the second. The tables may come from different
panels; agreement of their metric, unit and other meaning is not checked here. -/
theorem maxExcess_lt_for_admitted_iff {rates₁ decays₁ rates₂ decays₂ : ℕ}
    (first : ReadingTable rates₁ decays₁) (second : ReadingTable rates₂ decays₂)
    (declared₁ : Finset (Fin rates₁)) (h₁ : declared₁.Nonempty)
    (declared₂ : Finset (Fin rates₂)) (h₂ : declared₂.Nonempty)
    (d : Fin decays₁) (e : Fin decays₂) :
    (∀ (score₁ : ScoreTable rates₁ decays₁) (score₂ : ScoreTable rates₂ decays₂),
        Admitted first score₁ → Admitted second score₂ →
          maxExcess score₁ declared₁ h₁ d < maxExcess score₂ declared₂ h₂ e) ↔
      maxRobustThreshold first declared₁ h₁ d <
        maxPossibleThreshold second declared₂ h₂ e := by
  constructor
  · intro h
    have hlt := h (disfavoring first d) (favoring second e) (admitted_disfavoring first d)
      (admitted_favoring second e)
    rwa [maxExcess_disfavoring, maxExcess_favoring] at hlt
  · intro hsep score₁ score₂ hadm₁ hadm₂
    exact lt_of_le_of_lt (maxExcess_le_maxRobustThreshold hadm₁ declared₁ h₁ d)
      (lt_of_lt_of_le hsep (maxPossibleThreshold_le_maxExcess hadm₂ declared₂ h₂ e))

/-! ## Every possible decay at once -/

/-- One admitted table for the tolerance `ε`: in row `a`, a decay passing the
possibility test takes the larger of its lower end and the lowest upper end of the row
(the decay itself shows that the row is nonempty); every other decay takes its upper
end. -/
def realizingPossible {rates decays : ℕ} (table : ReadingTable rates decays) (ε : ℚ)
    (a : Fin rates) (e : Fin decays) : ℚ :=
  if PossiblyNear table a ε e then
    max (table a e).lower
      (minimum Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩)
  else (table a e).upper

theorem admitted_realizingPossible {rates decays : ℕ} (table : ReadingTable rates decays)
    (ε : ℚ) : Admitted table (realizingPossible table ε) := by
  intro a e
  have hlow : minimum Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩ ≤
      (table a e).upper :=
    minimum_le Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩
      (Finset.mem_univ e)
  unfold realizingPossible
  split_ifs
  · exact ⟨le_max_left _ _, max_le (table a e).lower_le_upper hlow⟩
  · exact ⟨(table a e).lower_le_upper, le_rfl⟩

/-- In that table the near-optimal set of every row is exactly the possible set. -/
theorem sliceNear_realizingPossible {rates decays : ℕ} (table : ReadingTable rates decays)
    (ε : ℚ) (a : Fin rates) :
    sliceNear (realizingPossible table ε) a ε = possibleNear table a ε := by
  apply Finset.Subset.antisymm
  · exact sliceNear_subset_possibleNear (admitted_realizingPossible table ε) a ε
  · intro d hd
    have hpossible : PossiblyNear table a ε d := (mem_possibleNear_iff table a ε d).mp hd
    obtain ⟨m, -, hm⟩ :=
      minimum_attained Finset.univ (fun f => (table a f).upper) ⟨d, Finset.mem_univ d⟩
    have hmin : ∀ e : Fin decays,
        minimum Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩ =
          (table a m).upper :=
      fun _ => hm.symm
    have hlow : (table a d).lower ≤ (table a m).upper + ε := by
      by_cases hmd : m = d
      · rw [hmd]
        linarith [(table a d).lower_le_upper, hpossible.1]
      · exact hpossible.2 m hmd
    have hvalue : realizingPossible table ε a d ≤ (table a m).upper + ε := by
      have heq := hmin d
      unfold realizingPossible
      rw [ite_eq_left hpossible]
      apply max_le hlow
      linarith [hpossible.1]
    have hge : ∀ e, (table a m).upper ≤ realizingPossible table ε a e := by
      intro e
      have hle : minimum Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩ ≤
          (table a e).upper :=
        minimum_le Finset.univ (fun f => (table a f).upper) ⟨e, Finset.mem_univ e⟩
          (Finset.mem_univ e)
      have heq := hmin e
      unfold realizingPossible
      split_ifs
      · exact (le_of_eq heq.symm).trans (le_max_right _ _)
      · linarith
    rw [mem_sliceNear_iff]
    intro e
    linarith [hge e]

/-- One admitted table makes every decay that passes the possibility test near-optimal
in its row, for all rows at once. The possible sets at one tolerance are therefore
jointly attained; the attaining table is some admitted table, not the historical one. -/
theorem exists_admitted_realizing_possible {rates decays : ℕ}
    (table : ReadingTable rates decays) (ε : ℚ) :
    ∃ score : ScoreTable rates decays, Admitted table score ∧
      ∀ a, sliceNear score a ε = possibleNear table a ε :=
  ⟨realizingPossible table ε, admitted_realizingPossible table ε,
    sliceNear_realizingPossible table ε⟩

/-- The same table makes every decay of `possibleCommon` near-optimal at every declared
rate at once. -/
theorem commonNear_realizingPossible {rates decays : ℕ} (table : ReadingTable rates decays)
    (declared : Finset (Fin rates)) (ε : ℚ) :
    commonNear (realizingPossible table ε) declared ε = possibleCommon table declared ε := by
  ext d
  rw [mem_commonNear_iff, mem_possibleCommon_iff]
  constructor
  · intro h a ha
    have hmem := h a ha
    rw [sliceNear_realizingPossible table ε a] at hmem
    exact (mem_possibleNear_iff table a ε d).mp hmem
  · intro h a ha
    rw [sliceNear_realizingPossible table ε a]
    exact (mem_possibleNear_iff table a ε d).mpr (h a ha)

end AdamW.ReportedSurface
