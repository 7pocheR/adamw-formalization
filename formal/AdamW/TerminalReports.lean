import AdamW.MatchedLossSelection
import AdamW.EmpiricalConfigurationOrder

/-!
Finite reports for printed comparisons whose numerical content is determined
by supplied records although the accompanying words name no criterion. Every
report is computed with the existing finite comparison definitions: minimizer
sets, minimum values, first indices, matched pairs, coordinate queries and
count-derived rank intervals. No tolerance, frequency, magnitude or tie order
is chosen. Ties and empty or missing inputs remain explicit. The reports
concern the supplied records only; they do not establish execution, a
historical protocol or a population conclusion.
-/

namespace AdamW.TerminalReports

open ExperimentComparisons ExperimentDesign ExperimentSelection MatchedLoss

/-! ### Sign counts -/

section Signs

variable {α : Type*}

/-- The numbers of indices with negative, zero and positive difference. -/
structure SignCounts where
  negative : ℕ
  zero : ℕ
  positive : ℕ
  deriving DecidableEq, Repr

/-- Sign counts of a rational difference over a finite set of indices. -/
def signCounts (indices : Finset α) (difference : α → ℚ) : SignCounts :=
  ⟨(indices.filter fun a => difference a < 0).card,
    (indices.filter fun a => difference a = 0).card,
    (indices.filter fun a => 0 < difference a).card⟩

/-- The three counts partition the index set. -/
theorem signCounts_total (indices : Finset α) (difference : α → ℚ) :
    (signCounts indices difference).negative + (signCounts indices difference).zero +
      (signCounts indices difference).positive = indices.card := by
  have negatives : (indices.filter fun a => difference a < 0).card +
      (indices.filter fun a => ¬ difference a < 0).card = indices.card :=
    Finset.card_filter_add_card_filter_not _
  have rest : ((indices.filter fun a => ¬ difference a < 0).filter
        fun a => difference a = 0).card +
      ((indices.filter fun a => ¬ difference a < 0).filter
        fun a => ¬ difference a = 0).card =
        (indices.filter fun a => ¬ difference a < 0).card :=
    Finset.card_filter_add_card_filter_not _
  have zeros : ((indices.filter fun a => ¬ difference a < 0).filter
      fun a => difference a = 0) = indices.filter fun a => difference a = 0 := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro a _
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨by simp [h], h⟩
  have positives : ((indices.filter fun a => ¬ difference a < 0).filter
      fun a => ¬ difference a = 0) = indices.filter fun a => 0 < difference a := by
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro a _
    constructor
    · rintro ⟨notNegative, nonzero⟩
      exact lt_of_le_of_ne (not_lt.mp notNegative) (Ne.symm nonzero)
    · intro h
      exact ⟨not_lt.mpr h.le, h.ne'⟩
  rw [zeros, positives] at rest
  change (indices.filter fun a => difference a < 0).card +
      (indices.filter fun a => difference a = 0).card +
      (indices.filter fun a => 0 < difference a).card = indices.card
  omega

theorem signCounts_negative_eq_card_iff (indices : Finset α) (difference : α → ℚ) :
    (signCounts indices difference).negative = indices.card ↔
      ∀ a ∈ indices, difference a < 0 := by
  change (indices.filter fun a => difference a < 0).card = indices.card ↔ _
  exact Finset.card_filter_eq_iff

theorem signCounts_negative_pos_iff (indices : Finset α) (difference : α → ℚ) :
    0 < (signCounts indices difference).negative ↔ ∃ a ∈ indices, difference a < 0 := by
  change 0 < (indices.filter fun a => difference a < 0).card ↔ _
  rw [Finset.card_pos, Finset.filter_nonempty_iff]

theorem signCounts_positive_pos_iff (indices : Finset α) (difference : α → ℚ) :
    0 < (signCounts indices difference).positive ↔ ∃ a ∈ indices, 0 < difference a := by
  change 0 < (indices.filter fun a => 0 < difference a).card ↔ _
  rw [Finset.card_pos, Finset.filter_nonempty_iff]

theorem signCounts_zero_pos_iff (indices : Finset α) (difference : α → ℚ) :
    0 < (signCounts indices difference).zero ↔ ∃ a ∈ indices, difference a = 0 := by
  change 0 < (indices.filter fun a => difference a = 0).card ↔ _
  rw [Finset.card_pos, Finset.filter_nonempty_iff]

end Signs

/-! ### Values at most a level -/

section Levels

variable {α : Type*}

/-- Indices whose value is at most the level. -/
def atMost (indices : Finset α) (value : α → ℚ) (level : ℚ) : Finset α :=
  indices.filter fun a => value a ≤ level

@[simp] theorem mem_atMost_iff (indices : Finset α) (value : α → ℚ) (level : ℚ) (a : α) :
    a ∈ atMost indices value level ↔ a ∈ indices ∧ value a ≤ level :=
  Finset.mem_filter

theorem atMost_mono (indices : Finset α) (value : α → ℚ) {level level' : ℚ}
    (h : level ≤ level') : atMost indices value level ⊆ atMost indices value level' := by
  intro a ha
  obtain ⟨member, below⟩ := (mem_atMost_iff _ _ _ _).mp ha
  exact (mem_atMost_iff _ _ _ _).mpr ⟨member, below.trans h⟩

/-- Between two levels the set changes exactly when some value lies in the
half-open interval from the lower level, excluded, to the upper, included. -/
theorem atMost_eq_iff (indices : Finset α) (value : α → ℚ) {level level' : ℚ}
    (h : level ≤ level') :
    atMost indices value level = atMost indices value level' ↔
      ∀ a ∈ indices, ¬ (level < value a ∧ value a ≤ level') := by
  constructor
  · rintro same a ha ⟨above, below⟩
    have member : a ∈ atMost indices value level' := (mem_atMost_iff _ _ _ _).mpr ⟨ha, below⟩
    rw [← same] at member
    exact (not_le.mpr above) ((mem_atMost_iff _ _ _ _).mp member).2
  · intro between
    apply Finset.ext
    intro a
    rw [mem_atMost_iff, mem_atMost_iff]
    constructor
    · rintro ⟨ha, below⟩
      exact ⟨ha, below.trans h⟩
    · rintro ⟨ha, below⟩
      refine ⟨ha, ?_⟩
      by_contra above
      exact between a ha ⟨not_le.mp above, below⟩

/-- Every level gives either the empty set or the set at some attained value
not exceeding it. Finitely many values therefore determine all levels. -/
theorem atMost_eq_at_value (indices : Finset α) (value : α → ℚ) (level : ℚ) :
    atMost indices value level = ∅ ∨
      ∃ a ∈ indices, value a ≤ level ∧
        atMost indices value level = atMost indices value (value a) := by
  by_cases nonempty : (atMost indices value level).Nonempty
  · right
    obtain ⟨a, ha, largest⟩ :=
      Finset.exists_max_image (atMost indices value level) value nonempty
    obtain ⟨member, below⟩ := (mem_atMost_iff _ _ _ _).mp ha
    refine ⟨a, member, below, ?_⟩
    apply Finset.ext
    intro b
    rw [mem_atMost_iff, mem_atMost_iff]
    constructor
    · rintro ⟨hb, bBelow⟩
      exact ⟨hb, largest b ((mem_atMost_iff _ _ _ _).mpr ⟨hb, bBelow⟩)⟩
    · rintro ⟨hb, bBelow⟩
      exact ⟨hb, bBelow.trans below⟩
  · left
    exact Finset.not_nonempty_iff_eq_empty.mp nonempty

/-- A nonempty set all of whose members satisfy a property: exactly the levels
from the least value, included, to the least value of a failing index,
excluded. Without failing indices there is no upper limit. -/
theorem atMost_all_iff (indices : Finset α) (value : α → ℚ) (good : α → Prop)
    [DecidablePred good] (level : ℚ) :
    ((atMost indices value level).Nonempty ∧ ∀ a ∈ atMost indices value level, good a) ↔
      (∃ m, minimumValue indices value = some m ∧ m ≤ level) ∧
        ∀ m, minimumValue (indices.filter fun a => ¬ good a) value = some m → level < m := by
  constructor
  · rintro ⟨⟨a, ha⟩, everyGood⟩
    obtain ⟨member, below⟩ := (mem_atMost_iff _ _ _ _).mp ha
    have nonempty : indices.Nonempty := ⟨a, member⟩
    have attained : minimumValue indices value = some (minimum indices value nonempty) := by
      rw [minimumValue, dite_eq_left nonempty]
    refine ⟨⟨minimum indices value nonempty, attained,
      (minimum_le indices value nonempty member).trans below⟩, ?_⟩
    intro m hm
    obtain ⟨b, hb, rfl⟩ := (minimumValue_eq_some_iff _ _ _).mp hm
    obtain ⟨bMember, bad⟩ := Finset.mem_filter.mp hb.1
    by_contra notAbove
    exact bad (everyGood b ((mem_atMost_iff _ _ _ _).mpr ⟨bMember, not_lt.mp notAbove⟩))
  · rintro ⟨⟨m, hm, below⟩, noBad⟩
    obtain ⟨a, ha, rfl⟩ := (minimumValue_eq_some_iff _ _ _).mp hm
    refine ⟨⟨a, (mem_atMost_iff _ _ _ _).mpr ⟨ha.1, below⟩⟩, ?_⟩
    intro b hb
    obtain ⟨bMember, bBelow⟩ := (mem_atMost_iff _ _ _ _).mp hb
    by_contra bad
    have failing : b ∈ indices.filter fun a => ¬ good a := Finset.mem_filter.mpr ⟨bMember, bad⟩
    have nonempty : (indices.filter fun a => ¬ good a).Nonempty := ⟨b, failing⟩
    have attained : minimumValue (indices.filter fun a => ¬ good a) value =
        some (minimum (indices.filter fun a => ¬ good a) value nonempty) := by
      rw [minimumValue, dite_eq_left nonempty]
    have above := noBad _ attained
    have least := minimum_le (indices.filter fun a => ¬ good a) value nonempty failing
    linarith

/-- Some member satisfies a property: exactly the levels from the least value
of a satisfying index onward. -/
theorem atMost_exists_iff (indices : Finset α) (value : α → ℚ) (good : α → Prop)
    [DecidablePred good] (level : ℚ) :
    (∃ a ∈ atMost indices value level, good a) ↔
      ∃ m, minimumValue (indices.filter good) value = some m ∧ m ≤ level := by
  constructor
  · rintro ⟨a, ha, satisfied⟩
    obtain ⟨member, below⟩ := (mem_atMost_iff _ _ _ _).mp ha
    have inGood : a ∈ indices.filter good := Finset.mem_filter.mpr ⟨member, satisfied⟩
    have nonempty : (indices.filter good).Nonempty := ⟨a, inGood⟩
    have attained : minimumValue (indices.filter good) value =
        some (minimum (indices.filter good) value nonempty) := by
      rw [minimumValue, dite_eq_left nonempty]
    exact ⟨minimum (indices.filter good) value nonempty, attained,
      (minimum_le _ value nonempty inGood).trans below⟩
  · rintro ⟨m, hm, below⟩
    obtain ⟨a, ha, rfl⟩ := (minimumValue_eq_some_iff _ _ _).mp hm
    obtain ⟨member, satisfied⟩ := Finset.mem_filter.mp ha.1
    exact ⟨a, (mem_atMost_iff _ _ _ _).mpr ⟨member, below⟩, satisfied⟩

end Levels

/-! ### Matched training loss at every tolerance -/

section ToleranceProfile

variable {n classes rB dB kB rC dC kC : ℕ} {s : EvaluationSet n classes}
  (baseline : ComparisonSide s rB dB kB) (candidate : ComparisonSide s rC dC kC)

/-- Every pair of eligible observations, before any tolerance is applied. -/
def eligiblePairs : Finset (ObservationIndex rB dB kB × ObservationIndex rC dC kC) :=
  MatchedLoss.eligibleIndices baseline ×ˢ MatchedLoss.eligibleIndices candidate

/-- The least tolerance at which a pair is matched: the absolute difference of
its two supplied training losses. -/
def matchingThreshold (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) : ℚ :=
  |lossGap baseline candidate pair|

theorem matchedPairs_eq_atMost (tolerance : ℚ) :
    matchedPairs baseline candidate tolerance =
      atMost (eligiblePairs baseline candidate) (matchingThreshold baseline candidate)
        tolerance := by
  apply Finset.ext
  intro pair
  rw [mem_matchedPairs_iff, mem_atMost_iff, eligiblePairs, Finset.mem_product, and_assoc]
  exact Iff.rfl

theorem mem_matchedPairs_iff_threshold (tolerance : ℚ)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ matchedPairs baseline candidate tolerance ↔
      pair ∈ eligiblePairs baseline candidate ∧
        matchingThreshold baseline candidate pair ≤ tolerance := by
  rw [matchedPairs_eq_atMost, mem_atMost_iff]

theorem matchingThreshold_nonneg (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    0 ≤ matchingThreshold baseline candidate pair :=
  abs_nonneg _

/-- An eligible pair is matched at its threshold and at no smaller tolerance. -/
theorem matchingThreshold_least {pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC}
    (eligible : pair ∈ eligiblePairs baseline candidate) :
    pair ∈ matchedPairs baseline candidate (matchingThreshold baseline candidate pair) ∧
      ∀ tolerance, tolerance < matchingThreshold baseline candidate pair →
        pair ∉ matchedPairs baseline candidate tolerance := by
  refine ⟨(mem_matchedPairs_iff_threshold _ _ _ _).mpr ⟨eligible, le_rfl⟩, ?_⟩
  intro tolerance below member
  exact (not_le.mpr below) ((mem_matchedPairs_iff_threshold _ _ _ _).mp member).2

/-- The matched set changes between two tolerances exactly at the thresholds
of eligible pairs. -/
theorem matchedPairs_eq_iff {tolerance tolerance' : ℚ} (h : tolerance ≤ tolerance') :
    matchedPairs baseline candidate tolerance = matchedPairs baseline candidate tolerance' ↔
      ∀ pair ∈ eligiblePairs baseline candidate,
        ¬ (tolerance < matchingThreshold baseline candidate pair ∧
          matchingThreshold baseline candidate pair ≤ tolerance') := by
  rw [matchedPairs_eq_atMost, matchedPairs_eq_atMost]
  exact atMost_eq_iff _ _ h

/-- Each tolerance gives the empty set or the matched set at one threshold. -/
theorem matchedPairs_at_threshold (tolerance : ℚ) :
    matchedPairs baseline candidate tolerance = ∅ ∨
      ∃ pair ∈ eligiblePairs baseline candidate,
        matchingThreshold baseline candidate pair ≤ tolerance ∧
          matchedPairs baseline candidate tolerance =
            matchedPairs baseline candidate (matchingThreshold baseline candidate pair) := by
  simp only [matchedPairs_eq_atMost]
  exact atMost_eq_at_value _ _ _

/-- Candidate-minus-baseline test error at the two observations of a pair. -/
def matchedTestDifference (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) : ℚ :=
  (pairReport baseline candidate metric pair).testDifference

theorem matchedTestDifference_neg_iff (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    matchedTestDifference baseline candidate metric pair < 0 ↔
      ObservedImprovement metric s (baseline.data.observations pair.1).predictions
        (candidate.data.observations pair.2).predictions :=
  testDifference_neg_iff baseline candidate metric pair

/-- Sign counts of the test difference over the pairs matched at a tolerance. -/
def toleranceSignCounts (metric : ClassificationMetric) (tolerance : ℚ) : SignCounts :=
  signCounts (matchedPairs baseline candidate tolerance)
    (matchedTestDifference baseline candidate metric)

theorem toleranceSignCounts_total (metric : ClassificationMetric) (tolerance : ℚ) :
    (toleranceSignCounts baseline candidate metric tolerance).negative +
        (toleranceSignCounts baseline candidate metric tolerance).zero +
        (toleranceSignCounts baseline candidate metric tolerance).positive =
      (matchedPairs baseline candidate tolerance).card :=
  signCounts_total _ _

/-- The least tolerance matching some pair; `none` without eligible pairs. -/
def firstMatchingTolerance : Option ℚ :=
  minimumValue (eligiblePairs baseline candidate) (matchingThreshold baseline candidate)

/-- The least tolerance matching a pair with lower candidate test error. -/
def firstImprovingTolerance (metric : ClassificationMetric) : Option ℚ :=
  minimumValue ((eligiblePairs baseline candidate).filter fun pair =>
    matchedTestDifference baseline candidate metric pair < 0) (matchingThreshold baseline candidate)

/-- The least tolerance matching a pair without lower candidate test error. -/
def firstNonImprovingTolerance (metric : ClassificationMetric) : Option ℚ :=
  minimumValue ((eligiblePairs baseline candidate).filter fun pair =>
    ¬ matchedTestDifference baseline candidate metric pair < 0)
    (matchingThreshold baseline candidate)

theorem firstMatchingTolerance_eq_none_iff :
    firstMatchingTolerance baseline candidate = none ↔ eligiblePairs baseline candidate = ∅ :=
  minimumValue_eq_none_iff _ _

/-- The tolerances at which some pair is matched and every matched pair has
lower candidate test error form the interval from the first matching
tolerance, included, to the first non-improving tolerance, excluded. -/
theorem all_matched_improve_iff (metric : ClassificationMetric) (tolerance : ℚ) :
    ((matchedPairs baseline candidate tolerance).Nonempty ∧
        ∀ pair ∈ matchedPairs baseline candidate tolerance,
          matchedTestDifference baseline candidate metric pair < 0) ↔
      (∃ m, firstMatchingTolerance baseline candidate = some m ∧ m ≤ tolerance) ∧
        ∀ m, firstNonImprovingTolerance baseline candidate metric = some m → tolerance < m := by
  rw [matchedPairs_eq_atMost]
  exact atMost_all_iff _ _
    (fun pair => matchedTestDifference baseline candidate metric pair < 0) _

/-- The tolerances at which some matched pair has lower candidate test error
are those from the first improving tolerance onward. -/
theorem some_matched_improves_iff (metric : ClassificationMetric) (tolerance : ℚ) :
    (∃ pair ∈ matchedPairs baseline candidate tolerance,
        matchedTestDifference baseline candidate metric pair < 0) ↔
      ∃ m, firstImprovingTolerance baseline candidate metric = some m ∧ m ≤ tolerance := by
  rw [matchedPairs_eq_atMost]
  exact atMost_exists_iff _ _
    (fun pair => matchedTestDifference baseline candidate metric pair < 0) _

/-- Every eligible pair with its threshold and its test difference. This finite
table determines the matched pairs and their differences at every tolerance. -/
def toleranceTable (metric : ClassificationMetric) :
    Finset ((ObservationIndex rB dB kB × ObservationIndex rC dC kC) × ℚ × ℚ) :=
  (eligiblePairs baseline candidate).image fun pair =>
    (pair, matchingThreshold baseline candidate pair,
      matchedTestDifference baseline candidate metric pair)

/-- The table has exactly one row per eligible pair. -/
theorem toleranceTable_card (metric : ClassificationMetric) :
    (toleranceTable baseline candidate metric).card = (eligiblePairs baseline candidate).card :=
  Finset.card_image_of_injective _ fun _ _ same => congrArg Prod.fst same

theorem mem_toleranceTable_iff (metric : ClassificationMetric)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) (threshold difference : ℚ) :
    (pair, threshold, difference) ∈ toleranceTable baseline candidate metric ↔
      pair ∈ eligiblePairs baseline candidate ∧
        threshold = matchingThreshold baseline candidate pair ∧
          difference = matchedTestDifference baseline candidate metric pair := by
  rw [toleranceTable, Finset.mem_image]
  constructor
  · rintro ⟨other, member, same⟩
    simp only [Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, rfl⟩ := same
    exact ⟨member, rfl, rfl⟩
  · rintro ⟨member, rfl, rfl⟩
    exact ⟨pair, member, rfl⟩

theorem matchedPairs_from_table (metric : ClassificationMetric) (tolerance : ℚ)
    (pair : ObservationIndex rB dB kB × ObservationIndex rC dC kC) :
    pair ∈ matchedPairs baseline candidate tolerance ↔
      ∃ threshold difference,
        (pair, threshold, difference) ∈ toleranceTable baseline candidate metric ∧
          threshold ≤ tolerance := by
  rw [mem_matchedPairs_iff_threshold]
  constructor
  · rintro ⟨member, below⟩
    exact ⟨_, _, (mem_toleranceTable_iff _ _ _ _ _ _).mpr ⟨member, rfl, rfl⟩, below⟩
  · rintro ⟨threshold, difference, row, below⟩
    obtain ⟨member, rfl, -⟩ := (mem_toleranceTable_iff _ _ _ _ _ _).mp row
    exact ⟨member, below⟩

end ToleranceProfile

/-! ### Complete families of present values -/

section Presence

variable {β γ : Type*} [Fintype β]

/-- The complete family of values, defined only when no entry is missing. -/
def allPresent (values : β → Option γ) : Option (β → γ) :=
  if h : ∀ b, (values b).isSome = true then some fun b => (values b).get (h b) else none

theorem allPresent_eq_some_iff (values : β → Option γ) (f : β → γ) :
    allPresent values = some f ↔ ∀ b, values b = some (f b) := by
  unfold allPresent
  split_ifs with h
  · constructor
    · intro hf b
      cases hf
      exact (Option.some_get (h b)).symm
    · intro hf
      congr 1
      funext b
      exact Option.some.inj ((Option.some_get (h b)).trans (hf b))
  · constructor
    · intro hf
      cases hf
    · intro hf
      exact (h fun b => by simp [hf b]).elim

theorem allPresent_eq_none_iff (values : β → Option γ) :
    allPresent values = none ↔ ∃ b, values b = none := by
  unfold allPresent
  split_ifs with h
  · constructor
    · intro hf
      cases hf
    · rintro ⟨b, hb⟩
      have present := h b
      simp [hb] at present
  · constructor
    · intro _
      by_contra absent
      apply h
      intro b
      cases hb : values b with
      | none => exact (absent ⟨b, hb⟩).elim
      | some x => rfl
    · intro _
      rfl

end Presence

/-! ### Schedule orders induced by best errors -/

section ScheduleOrder

variable {ι : Type*}

/-- Best baseline and candidate errors for each declared schedule. `none`
marks a missing or empty experiment; no value is substituted for it. -/
structure ScheduleBests (ι : Type*) where
  baseline : ι → Option ℚ
  candidate : ι → Option ℚ

namespace ScheduleBests

/-- Both best errors of one schedule, when both are present. -/
def entry (v : ScheduleBests ι) (σ : ι) : Option (ℚ × ℚ) :=
  match v.baseline σ, v.candidate σ with
  | some b, some c => some (b, c)
  | _, _ => none

theorem entry_eq_some_iff (v : ScheduleBests ι) (σ : ι) (b c : ℚ) :
    v.entry σ = some (b, c) ↔ v.baseline σ = some b ∧ v.candidate σ = some c := by
  unfold entry
  cases hb : v.baseline σ <;> cases hc : v.candidate σ <;> simp

theorem entry_eq_none_iff (v : ScheduleBests ι) (σ : ι) :
    v.entry σ = none ↔ v.baseline σ = none ∨ v.candidate σ = none := by
  unfold entry
  cases hb : v.baseline σ <;> cases hc : v.candidate σ <;> simp

variable [Fintype ι]

/-- Schedules lacking either best error. -/
def missing (v : ScheduleBests ι) : Finset ι :=
  Finset.univ.filter fun σ => v.entry σ = none

/-- The complete table of best errors, defined only when no schedule is missing. -/
def table (v : ScheduleBests ι) : Option (ι → ℚ × ℚ) :=
  allPresent v.entry

theorem mem_missing_iff (v : ScheduleBests ι) (σ : ι) :
    σ ∈ v.missing ↔ v.baseline σ = none ∨ v.candidate σ = none := by
  rw [missing, Finset.mem_filter, entry_eq_none_iff]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem table_eq_some_iff (v : ScheduleBests ι) (t : ι → ℚ × ℚ) :
    v.table = some t ↔ ∀ σ, v.baseline σ = some (t σ).1 ∧ v.candidate σ = some (t σ).2 := by
  rw [table, allPresent_eq_some_iff]
  exact forall_congr' fun σ => entry_eq_some_iff v σ (t σ).1 (t σ).2

theorem table_eq_none_iff (v : ScheduleBests ι) : v.table = none ↔ v.missing.Nonempty := by
  rw [table, allPresent_eq_none_iff]
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ⟩⟩
  · rintro ⟨σ, hσ⟩
    exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩

end ScheduleBests

variable [Fintype ι]

/-- Candidate-minus-baseline best error of a schedule in a complete table. -/
def bestDifference (t : ι → ℚ × ℚ) (σ : ι) : ℚ := (t σ).2 - (t σ).1

/-- Schedule order by the baseline's best error. -/
def baselineScore (t : ι → ℚ × ℚ) (σ : ι) : ℚ := (t σ).1

/-- Schedule order by the candidate's best error. -/
def candidateScore (t : ι → ℚ × ℚ) (σ : ι) : ℚ := (t σ).2

/-- Ordered pairs whose first index has strictly lower score. -/
def strictlyLowerPairs (score : ι → ℚ) : Finset (ι × ι) :=
  Finset.univ.filter fun p => score p.1 < score p.2

/-- Ordered pairs of distinct indices with equal score. -/
def equalScorePairs [DecidableEq ι] (score : ι → ℚ) : Finset (ι × ι) :=
  Finset.univ.filter fun p => p.1 ≠ p.2 ∧ score p.1 = score p.2

/-- The difference is strictly lower wherever the score is strictly lower:
the printed ordering statement read under one declared score order. -/
def DifferencesFollow (score difference : ι → ℚ) : Prop :=
  ∀ σ τ, score σ < score τ → difference σ < difference τ

instance decidableDifferencesFollow (score difference : ι → ℚ) :
    Decidable (DifferencesFollow score difference) :=
  inferInstanceAs (Decidable (∀ σ τ, score σ < score τ → difference σ < difference τ))

/-- Strictly lower pairs at which the difference is not strictly lower. -/
def exceptionPairs (score difference : ι → ℚ) : Finset (ι × ι) :=
  (strictlyLowerPairs score).filter fun p => ¬ difference p.1 < difference p.2

theorem mem_strictlyLowerPairs_iff (score : ι → ℚ) (p : ι × ι) :
    p ∈ strictlyLowerPairs score ↔ score p.1 < score p.2 := by
  rw [strictlyLowerPairs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem mem_equalScorePairs_iff [DecidableEq ι] (score : ι → ℚ) (p : ι × ι) :
    p ∈ equalScorePairs score ↔ p.1 ≠ p.2 ∧ score p.1 = score p.2 := by
  rw [equalScorePairs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem differencesFollow_iff (score difference : ι → ℚ) :
    DifferencesFollow score difference ↔ exceptionPairs score difference = ∅ := by
  rw [exceptionPairs, Finset.filter_eq_empty_iff]
  constructor
  · intro follow p hp exception
    exact exception (follow p.1 p.2 ((mem_strictlyLowerPairs_iff _ _).mp hp))
  · intro empty σ τ lower
    by_contra notLower
    exact empty ((mem_strictlyLowerPairs_iff score (σ, τ)).mpr lower) notLower

/-- Strictly lower pairs at which the difference is strictly larger. -/
def reversedPairs (score difference : ι → ℚ) : Finset (ι × ι) :=
  (strictlyLowerPairs score).filter fun p => difference p.2 < difference p.1

/-- Strictly lower pairs at which the two differences are equal. -/
def tiedDifferencePairs (score difference : ι → ℚ) : Finset (ι × ι) :=
  (strictlyLowerPairs score).filter fun p => difference p.1 = difference p.2

/-- The non-strict reading: the difference is not larger wherever the score is
strictly lower. -/
def DifferencesWeaklyFollow (score difference : ι → ℚ) : Prop :=
  ∀ σ τ, score σ < score τ → difference σ ≤ difference τ

instance decidableDifferencesWeaklyFollow (score difference : ι → ℚ) :
    Decidable (DifferencesWeaklyFollow score difference) :=
  inferInstanceAs (Decidable (∀ σ τ, score σ < score τ → difference σ ≤ difference τ))

theorem differencesWeaklyFollow_iff (score difference : ι → ℚ) :
    DifferencesWeaklyFollow score difference ↔ reversedPairs score difference = ∅ := by
  rw [reversedPairs, Finset.filter_eq_empty_iff]
  constructor
  · intro follow p hp reversed
    exact (not_lt.mpr (follow p.1 p.2 ((mem_strictlyLowerPairs_iff _ _).mp hp))) reversed
  · intro empty σ τ lower
    by_contra larger
    exact empty ((mem_strictlyLowerPairs_iff score (σ, τ)).mpr lower) (not_le.mp larger)

/-- The exceptions to the strict reading are the reversed pairs together with
the pairs of tied differences, and these two sets are disjoint. -/
theorem exceptionPairs_eq_union [DecidableEq ι] (score difference : ι → ℚ) :
    exceptionPairs score difference =
        reversedPairs score difference ∪ tiedDifferencePairs score difference ∧
      Disjoint (reversedPairs score difference) (tiedDifferencePairs score difference) := by
  constructor
  · apply Finset.ext
    intro p
    simp only [exceptionPairs, reversedPairs, tiedDifferencePairs, Finset.mem_union,
      Finset.mem_filter]
    constructor
    · rintro ⟨lower, notLess⟩
      rcases lt_or_eq_of_le (not_lt.mp notLess) with larger | same
      · exact Or.inl ⟨lower, larger⟩
      · exact Or.inr ⟨lower, same.symm⟩
    · rintro (⟨lower, larger⟩ | ⟨lower, same⟩)
      · exact ⟨lower, not_lt.mpr larger.le⟩
      · exact ⟨lower, by rw [same]; exact lt_irrefl _⟩
  · apply Finset.disjoint_left.mpr
    intro p reversed tied
    have larger := (Finset.mem_filter.mp reversed).2
    have same := (Finset.mem_filter.mp tied).2
    rw [same] at larger
    exact lt_irrefl _ larger

omit [Fintype ι] in
/-- Score orders with the same strict comparisons give the same statement. -/
theorem differencesFollow_congr (score score' difference : ι → ℚ)
    (same : ∀ σ τ, score σ < score τ ↔ score' σ < score' τ) :
    DifferencesFollow score difference ↔ DifferencesFollow score' difference := by
  constructor
  · intro follow σ τ lower
    exact follow σ τ ((same σ τ).mpr lower)
  · intro follow σ τ lower
    exact follow σ τ ((same σ τ).mp lower)

theorem lt_iff_abs_lt_of_neg {x y : ℚ} (hx : x < 0) (hy : y < 0) : x < y ↔ |y| < |x| := by
  rw [abs_of_neg hx, abs_of_neg hy]
  constructor
  · intro h
    linarith
  · intro h
    linarith

omit [Fintype ι] in
/-- When every difference is negative, comparing signed differences and
comparing their magnitudes give the same ordering statement. -/
theorem differencesFollow_iff_magnitudes (score difference : ι → ℚ)
    (negative : ∀ σ, difference σ < 0) :
    DifferencesFollow score difference ↔
      ∀ σ τ, score σ < score τ → |difference τ| < |difference σ| := by
  constructor
  · intro follow σ τ lower
    exact (lt_iff_abs_lt_of_neg (negative σ) (negative τ)).mp (follow σ τ lower)
  · intro magnitudes σ τ lower
    exact (lt_iff_abs_lt_of_neg (negative σ) (negative τ)).mpr (magnitudes σ τ lower)

end ScheduleOrder

section BestErrors

variable {n classes k r d : ℕ} {u : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design u k} {grid : ParameterGrid r d}

/-- The full-grid minimum at the selected endpoints; `none` without an
eligible checkpoint or without a declared cell. -/
def bestError (e : Experiment s design grid) (metric : ClassificationMetric) : Option ℚ :=
  (e.bestSummary metric).map BestSummary.minimumRate

theorem bestError_eq_some_iff (e : Experiment s design grid) (metric : ClassificationMetric)
    (v : ℚ) :
    bestError e metric = some v ↔
      ∃ h : design.plan.eligible.Nonempty, (e.surface h).gridMinimum metric = some v := by
  constructor
  · intro hv
    obtain ⟨result, hr, rfl⟩ := Option.map_eq_some_iff.mp hv
    obtain ⟨h, w, hw, rfl⟩ := (e.bestSummary_eq_some_iff metric _).mp hr
    exact ⟨h, hw⟩
  · rintro ⟨h, hv⟩
    exact congrArg (Option.map BestSummary.minimumRate) (e.bestSummary_at metric h hv)

theorem bestError_eq_none_iff (e : Experiment s design grid) (metric : ClassificationMetric) :
    bestError e metric = none ↔
      design.plan.eligible = ∅ ∨ (Finset.univ : Finset (Fin r × Fin d)) = ∅ := by
  rw [bestError, Option.map_eq_none_iff]
  exact e.bestSummary_none_iff metric

end BestErrors

/-- Best errors of baseline and candidate experiments for every declared
schedule; designs and grids may differ between schedules. -/
def scheduleBests {ι : Type*} {n classes : ℕ} {s : EvaluationSet n classes}
    {uB uC : ι → BudgetUnit} {kB kC rB rC dB dC : ι → ℕ}
    {designB : (σ : ι) → Design (uB σ) (kB σ)} {designC : (σ : ι) → Design (uC σ) (kC σ)}
    {gridB : (σ : ι) → ParameterGrid (rB σ) (dB σ)}
    {gridC : (σ : ι) → ParameterGrid (rC σ) (dC σ)}
    (baseline : (σ : ι) → Experiment s (designB σ) (gridB σ))
    (candidate : (σ : ι) → Experiment s (designC σ) (gridC σ))
    (metric : ClassificationMetric) : ScheduleBests ι :=
  ⟨fun σ => bestError (baseline σ) metric, fun σ => bestError (candidate σ) metric⟩

/-! ### Sign counts over settings and epochs -/

section SignTables

variable {σ τ : Type*}

theorem card_filter_product (left : Finset σ) (right : Finset τ) (P : σ → τ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((left ×ˢ right).filter fun x => P x.1 x.2).card =
      ∑ a ∈ left, (right.filter fun b => P a b).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]

theorem card_filter_product_right (left : Finset σ) (right : Finset τ) (P : σ → τ → Prop)
    [∀ a b, Decidable (P a b)] :
    ((left ×ˢ right).filter fun x => P x.1 x.2).card =
      ∑ b ∈ right, (left.filter fun a => P a b).card := by
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product_right]

variable {k : ℕ}

/-- Sign counts at one epoch over the declared settings. -/
def epochSignCounts (settings : Finset σ) (difference : σ → Fin k → ℚ) (i : Fin k) :
    SignCounts :=
  signCounts settings fun p => difference p i

/-- Sign counts of one setting over the declared epochs. -/
def settingSignCounts (epochs : Finset (Fin k)) (difference : σ → Fin k → ℚ) (p : σ) :
    SignCounts :=
  signCounts epochs (difference p)

/-- Sign counts over every declared setting and epoch together. -/
def tableSignCounts (settings : Finset σ) (epochs : Finset (Fin k))
    (difference : σ → Fin k → ℚ) : SignCounts :=
  signCounts (settings ×ˢ epochs) fun x => difference x.1 x.2

/-- The per-epoch counts are one marginal of the complete table. -/
theorem epochSignCounts_sum (settings : Finset σ) (epochs : Finset (Fin k))
    (difference : σ → Fin k → ℚ) :
    ∑ i ∈ epochs, (epochSignCounts settings difference i).negative =
        (tableSignCounts settings epochs difference).negative ∧
      ∑ i ∈ epochs, (epochSignCounts settings difference i).zero =
        (tableSignCounts settings epochs difference).zero ∧
      ∑ i ∈ epochs, (epochSignCounts settings difference i).positive =
        (tableSignCounts settings epochs difference).positive :=
  ⟨(card_filter_product_right settings epochs fun p i => difference p i < 0).symm,
    (card_filter_product_right settings epochs fun p i => difference p i = 0).symm,
    (card_filter_product_right settings epochs fun p i => 0 < difference p i).symm⟩

/-- The per-setting counts are the other marginal of the same table. -/
theorem settingSignCounts_sum (settings : Finset σ) (epochs : Finset (Fin k))
    (difference : σ → Fin k → ℚ) :
    ∑ p ∈ settings, (settingSignCounts epochs difference p).negative =
        (tableSignCounts settings epochs difference).negative ∧
      ∑ p ∈ settings, (settingSignCounts epochs difference p).zero =
        (tableSignCounts settings epochs difference).zero ∧
      ∑ p ∈ settings, (settingSignCounts epochs difference p).positive =
        (tableSignCounts settings epochs difference).positive :=
  ⟨(card_filter_product settings epochs fun p i => difference p i < 0).symm,
    (card_filter_product settings epochs fun p i => difference p i = 0).symm,
    (card_filter_product settings epochs fun p i => 0 < difference p i).symm⟩

end SignTables

section CurveDifferences

variable {n classes k rB dB rC dC : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {gridB : ParameterGrid rB dB} {gridC : ParameterGrid rC dC}
  {sizesB : ObservationIndex rB dB k → List ℕ} {sizesC : ObservationIndex rC dC k → List ℕ}

/-- Candidate-minus-baseline supplied training loss of a pair of settings at
the same checkpoint of a common design. -/
def lossDifference (baseline : LossExperiment s design gridB sizesB)
    (candidate : LossExperiment s design gridC sizesC)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) : ℚ :=
  candidate.loss (settings.2.1, settings.2.2, i) - baseline.loss (settings.1.1, settings.1.2, i)

/-- Candidate-minus-baseline test error of a pair of settings at the same
checkpoint of a common design. -/
def errorDifference (baseline : LossExperiment s design gridB sizesB)
    (candidate : LossExperiment s design gridC sizesC) (metric : ClassificationMetric)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) : ℚ :=
  (candidate.toExperiment.curves settings.2.1 settings.2.2).rate metric i -
    (baseline.toExperiment.curves settings.1.1 settings.1.2).rate metric i

theorem lossDifference_neg_iff (baseline : LossExperiment s design gridB sizesB)
    (candidate : LossExperiment s design gridC sizesC)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) :
    lossDifference baseline candidate settings i < 0 ↔
      candidate.loss (settings.2.1, settings.2.2, i) <
        baseline.loss (settings.1.1, settings.1.2, i) := by
  unfold lossDifference
  exact sub_neg

theorem errorDifference_neg_iff (baseline : LossExperiment s design gridB sizesB)
    (candidate : LossExperiment s design gridC sizesC) (metric : ClassificationMetric)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) :
    errorDifference baseline candidate metric settings i < 0 ↔
      ObservedImprovement metric s
        (baseline.observations (settings.1.1, settings.1.2, i)).predictions
        (candidate.observations (settings.2.1, settings.2.2, i)).predictions := by
  unfold errorDifference ObservedImprovement
  exact sub_neg

/-- Both supplied losses are the batch-weighted means of their own records. -/
theorem lossDifference_means (baseline : LossExperiment s design gridB sizesB)
    (candidate : LossExperiment s design gridC sizesC)
    (settings : (Fin rB × Fin dB) × (Fin rC × Fin dC)) (i : Fin k) :
    meanLoss (baseline.observations (settings.1.1, settings.1.2, i)).batches =
        some (baseline.loss (settings.1.1, settings.1.2, i)) ∧
      meanLoss (candidate.observations (settings.2.1, settings.2.2, i)).batches =
        some (candidate.loss (settings.2.1, settings.2.2, i)) :=
  ⟨baseline.loss_eq_meanLoss _, candidate.loss_eq_meanLoss _⟩

end CurveDifferences

/-! ### First crossings at every target -/

section Crossings

variable {k : ℕ}

/-- The earliest eligible index whose value is at most the target. -/
def firstAtMost (eligible : Finset (Fin k)) (value : Fin k → ℚ) (target : ℚ) :
    Option (Fin k) :=
  firstIndex (atMost eligible value target)

theorem firstAtMost_eq_some_iff (eligible : Finset (Fin k)) (value : Fin k → ℚ)
    (target : ℚ) (i : Fin k) :
    firstAtMost eligible value target = some i ↔
      i ∈ eligible ∧ value i ≤ target ∧ ∀ j ∈ eligible, value j ≤ target → i ≤ j := by
  rw [firstAtMost, firstIndex_eq_some_iff, mem_atMost_iff]
  constructor
  · rintro ⟨⟨member, below⟩, earliest⟩
    exact ⟨member, below, fun j hj hjt => earliest j ((mem_atMost_iff _ _ _ _).mpr ⟨hj, hjt⟩)⟩
  · rintro ⟨member, below, earliest⟩
    refine ⟨⟨member, below⟩, fun j hj => ?_⟩
    obtain ⟨jMember, jBelow⟩ := (mem_atMost_iff _ _ _ _).mp hj
    exact earliest j jMember jBelow

theorem firstAtMost_eq_none_iff (eligible : Finset (Fin k)) (value : Fin k → ℚ)
    (target : ℚ) :
    firstAtMost eligible value target = none ↔ ∀ i ∈ eligible, target < value i := by
  rw [firstAtMost, firstIndex_eq_none_iff]
  constructor
  · intro empty i hi
    by_contra notAbove
    have member : i ∈ atMost eligible value target :=
      (mem_atMost_iff _ _ _ _).mpr ⟨hi, not_lt.mp notAbove⟩
    rw [empty] at member
    exact Finset.notMem_empty i member
  · intro above
    apply Finset.eq_empty_of_forall_notMem
    intro i member
    obtain ⟨hi, below⟩ := (mem_atMost_iff _ _ _ _).mp member
    exact (not_le.mpr (above i hi)) below

/-- The existing curve crossing is this query on the curve's rates. -/
theorem firstCrossing_eq_firstAtMost {n classes : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet n classes} {plan : CheckpointPlan unit k} (curve : Curve s plan)
    (metric : ClassificationMetric) (target : ℚ) :
    curve.firstCrossing metric target = firstAtMost plan.eligible (curve.rate metric) target :=
  rfl

/-- Each target gives no crossing or the crossing at one attained value. -/
theorem firstAtMost_at_value (eligible : Finset (Fin k)) (value : Fin k → ℚ) (target : ℚ) :
    firstAtMost eligible value target = none ∨
      ∃ j ∈ eligible, value j ≤ target ∧
        firstAtMost eligible value target = firstAtMost eligible value (value j) := by
  rcases atMost_eq_at_value eligible value target with empty | ⟨j, hj, below, same⟩
  · left
    rw [firstAtMost, empty]
    exact (firstIndex_eq_none_iff _).mpr rfl
  · right
    refine ⟨j, hj, below, ?_⟩
    unfold firstAtMost
    rw [same]

/-- For every target that the baseline attains, the candidate attains it at
the same or an earlier eligible index. -/
def EarlierAtEveryTarget (eligible : Finset (Fin k)) (baseline candidate : Fin k → ℚ) : Prop :=
  ∀ target j, firstAtMost eligible baseline target = some j →
    ∃ i, firstAtMost eligible candidate target = some i ∧ i ≤ j

/-- The comparison over all targets is equivalent to a finite condition: every
eligible baseline value is matched or undercut by the candidate no later. -/
theorem earlierAtEveryTarget_iff (eligible : Finset (Fin k)) (baseline candidate : Fin k → ℚ) :
    EarlierAtEveryTarget eligible baseline candidate ↔
      ∀ j ∈ eligible, ∃ i ∈ eligible, i ≤ j ∧ candidate i ≤ baseline j := by
  constructor
  · intro earlier j hj
    have attained : (atMost eligible baseline (baseline j)).Nonempty :=
      ⟨j, (mem_atMost_iff _ _ _ _).mpr ⟨hj, le_rfl⟩⟩
    obtain ⟨j', hj'⟩ : ∃ j', firstAtMost eligible baseline (baseline j) = some j' :=
      (firstIndex_exists_iff _).mpr attained
    have earliest := (firstAtMost_eq_some_iff _ _ _ _).mp hj'
    obtain ⟨i, hi, before⟩ := earlier (baseline j) j' hj'
    have reached := (firstAtMost_eq_some_iff _ _ _ _).mp hi
    exact ⟨i, reached.1, before.trans (earliest.2.2 j hj le_rfl), reached.2.1⟩
  · intro dominated target j hj
    obtain ⟨jMember, jBelow, _⟩ := (firstAtMost_eq_some_iff _ _ _ _).mp hj
    obtain ⟨i, iMember, before, iValue⟩ := dominated j jMember
    have attained : (atMost eligible candidate target).Nonempty :=
      ⟨i, (mem_atMost_iff _ _ _ _).mpr ⟨iMember, iValue.trans jBelow⟩⟩
    obtain ⟨i', hi'⟩ : ∃ i', firstAtMost eligible candidate target = some i' :=
      (firstIndex_exists_iff _).mpr attained
    have earliest := (firstAtMost_eq_some_iff _ _ _ _).mp hi'
    exact ⟨i', hi', (earliest.2.2 i iMember (iValue.trans jBelow)).trans before⟩

theorem earlierAtEveryTarget_of_pointwise (eligible : Finset (Fin k))
    (baseline candidate : Fin k → ℚ) (pointwise : ∀ i ∈ eligible, candidate i ≤ baseline i) :
    EarlierAtEveryTarget eligible baseline candidate :=
  (earlierAtEveryTarget_iff _ _ _).mpr fun j hj => ⟨j, hj, le_rfl, pointwise j hj⟩

/-- On a monotone budget plan, an earlier index never has a larger budget. -/
theorem earlierAtEveryTarget_budget {unit : BudgetUnit} (plan : CheckpointPlan unit k)
    (baseline candidate : Fin k → ℚ)
    (earlier : EarlierAtEveryTarget plan.eligible baseline candidate) (target : ℚ) {j : Fin k}
    (found : firstAtMost plan.eligible baseline target = some j) :
    ∃ i, firstAtMost plan.eligible candidate target = some i ∧ plan.budget i ≤ plan.budget j := by
  obtain ⟨i, hi, before⟩ := earlier target j found
  exact ⟨i, hi, plan.budget_monotone before⟩

end Crossings

section LossCurves

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d} {sizes : ObservationIndex r d k → List ℕ}

/-- The supplied training-loss curve of one setting. -/
def lossCurve (e : LossExperiment s design grid sizes) (cell : Fin r × Fin d) : Fin k → ℚ :=
  fun i => e.loss (cell.1, cell.2, i)

end LossCurves

/-! ### Orders between sets of tied optima -/

section SetOrders

/-- Every value of the first set is strictly below every value of the second,
and neither set is empty. -/
def StrongBelow (lower upper : Finset ℚ) : Prop :=
  lower.Nonempty ∧ upper.Nonempty ∧ ∀ x ∈ lower, ∀ y ∈ upper, x < y

/-- Some value of the first set is strictly below some value of the second. -/
def WeakBelow (lower upper : Finset ℚ) : Prop :=
  ∃ x ∈ lower, ∃ y ∈ upper, x < y

instance decidableStrongBelow (lower upper : Finset ℚ) : Decidable (StrongBelow lower upper) :=
  inferInstanceAs (Decidable (lower.Nonempty ∧ upper.Nonempty ∧ ∀ x ∈ lower, ∀ y ∈ upper, x < y))

instance decidableWeakBelow (lower upper : Finset ℚ) : Decidable (WeakBelow lower upper) :=
  inferInstanceAs (Decidable (∃ x ∈ lower, ∃ y ∈ upper, x < y))

/-- Both sets are nonempty and no value of one equals a value of the other. -/
def StrongChange (former latter : Finset ℚ) : Prop :=
  former.Nonempty ∧ latter.Nonempty ∧ ∀ x ∈ former, ∀ y ∈ latter, x ≠ y

/-- Some value of one set differs from some value of the other. -/
def WeakChange (former latter : Finset ℚ) : Prop :=
  ∃ x ∈ former, ∃ y ∈ latter, x ≠ y

instance decidableStrongChange (former latter : Finset ℚ) :
    Decidable (StrongChange former latter) :=
  inferInstanceAs
    (Decidable (former.Nonempty ∧ latter.Nonempty ∧ ∀ x ∈ former, ∀ y ∈ latter, x ≠ y))

instance decidableWeakChange (former latter : Finset ℚ) : Decidable (WeakChange former latter) :=
  inferInstanceAs (Decidable (∃ x ∈ former, ∃ y ∈ latter, x ≠ y))

theorem StrongBelow.weakBelow {lower upper : Finset ℚ} (h : StrongBelow lower upper) :
    WeakBelow lower upper := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, everyGood⟩ := h
  exact ⟨x, hx, y, hy, everyGood x hx y hy⟩

theorem StrongBelow.not_weakBelow_swap {lower upper : Finset ℚ} (h : StrongBelow lower upper) :
    ¬ WeakBelow upper lower := by
  rintro ⟨y, hy, x, hx, less⟩
  exact (lt_asymm (h.2.2 x hx y hy)) less

theorem StrongBelow.strongChange {lower upper : Finset ℚ} (h : StrongBelow lower upper) :
    StrongChange lower upper :=
  ⟨h.1, h.2.1, fun x hx y hy => (h.2.2 x hx y hy).ne⟩

theorem StrongChange.weakChange {former latter : Finset ℚ} (h : StrongChange former latter) :
    WeakChange former latter := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, everyGood⟩ := h
  exact ⟨x, hx, y, hy, everyGood x hx y hy⟩

theorem not_strongBelow_empty_left (upper : Finset ℚ) : ¬ StrongBelow ∅ upper := by
  rintro ⟨⟨x, hx⟩, -⟩
  exact Finset.notMem_empty x hx

theorem not_strongBelow_empty_right (lower : Finset ℚ) : ¬ StrongBelow lower ∅ := by
  rintro ⟨-, ⟨y, hy⟩, -⟩
  exact Finset.notMem_empty y hy

theorem not_weakBelow_empty_left (upper : Finset ℚ) : ¬ WeakBelow ∅ upper := by
  rintro ⟨x, hx, -⟩
  exact Finset.notMem_empty x hx

theorem not_weakBelow_empty_right (lower : Finset ℚ) : ¬ WeakBelow lower ∅ := by
  rintro ⟨_, _, y, hy, _⟩
  exact Finset.notMem_empty y hy

/-- The strong order compares the largest lower value with the smallest upper value. -/
theorem strongBelow_iff_max_lt_min (lower upper : Finset ℚ) :
    StrongBelow lower upper ↔
      ∃ (hl : lower.Nonempty) (hu : upper.Nonempty), lower.max' hl < upper.min' hu := by
  constructor
  · rintro ⟨hl, hu, everyGood⟩
    exact ⟨hl, hu, everyGood _ (lower.max'_mem hl) _ (upper.min'_mem hu)⟩
  · rintro ⟨hl, hu, less⟩
    refine ⟨hl, hu, fun x hx y hy => ?_⟩
    exact lt_of_le_of_lt (lower.le_max' x hx) (lt_of_lt_of_le less (upper.min'_le y hy))

/-- The weak order compares the smallest lower value with the largest upper value. -/
theorem weakBelow_iff_min_lt_max (lower upper : Finset ℚ) :
    WeakBelow lower upper ↔
      ∃ (hl : lower.Nonempty) (hu : upper.Nonempty), lower.min' hl < upper.max' hu := by
  constructor
  · rintro ⟨x, hx, y, hy, less⟩
    exact ⟨⟨x, hx⟩, ⟨y, hy⟩,
      lt_of_le_of_lt (lower.min'_le x hx) (lt_of_lt_of_le less (upper.le_max' y hy))⟩
  · rintro ⟨hl, hu, less⟩
    exact ⟨_, lower.min'_mem hl, _, upper.max'_mem hu, less⟩

/-- On coordinates of tied optima, the strong order holds for every choice of
one optimum on each side, and both sides have optima. -/
theorem strongBelow_image_iff {α β : Type*} (left : Finset α) (right : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    StrongBelow (left.image f) (right.image g) ↔
      left.Nonempty ∧ right.Nonempty ∧ ∀ a ∈ left, ∀ b ∈ right, f a < g b := by
  rw [StrongBelow, Finset.image_nonempty, Finset.image_nonempty]
  constructor
  · rintro ⟨hl, hr, everyGood⟩
    exact ⟨hl, hr, fun a ha b hb =>
      everyGood _ (Finset.mem_image_of_mem f ha) _ (Finset.mem_image_of_mem g hb)⟩
  · rintro ⟨hl, hr, everyGood⟩
    refine ⟨hl, hr, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact everyGood a ha b hb

/-- On coordinates of tied optima, the weak order holds for some choice of one
optimum on each side. -/
theorem weakBelow_image_iff {α β : Type*} (left : Finset α) (right : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    WeakBelow (left.image f) (right.image g) ↔ ∃ a ∈ left, ∃ b ∈ right, f a < g b := by
  constructor
  · rintro ⟨x, hx, y, hy, less⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, ha, b, hb, less⟩
  · rintro ⟨a, ha, b, hb, less⟩
    exact ⟨f a, Finset.mem_image_of_mem f ha, g b, Finset.mem_image_of_mem g hb, less⟩

theorem strongChange_image_iff {α β : Type*} (left : Finset α) (right : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    StrongChange (left.image f) (right.image g) ↔
      left.Nonempty ∧ right.Nonempty ∧ ∀ a ∈ left, ∀ b ∈ right, f a ≠ g b := by
  rw [StrongChange, Finset.image_nonempty, Finset.image_nonempty]
  constructor
  · rintro ⟨hl, hr, everyGood⟩
    exact ⟨hl, hr, fun a ha b hb =>
      everyGood _ (Finset.mem_image_of_mem f ha) _ (Finset.mem_image_of_mem g hb)⟩
  · rintro ⟨hl, hr, everyGood⟩
    refine ⟨hl, hr, fun x hx y hy => ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact everyGood a ha b hb

theorem weakChange_image_iff {α β : Type*} (left : Finset α) (right : Finset β)
    (f : α → ℚ) (g : β → ℚ) :
    WeakChange (left.image f) (right.image g) ↔ ∃ a ∈ left, ∃ b ∈ right, f a ≠ g b := by
  constructor
  · rintro ⟨x, hx, y, hy, different⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨a, ha, b, hb, different⟩
  · rintro ⟨a, ha, b, hb, different⟩
    exact ⟨f a, Finset.mem_image_of_mem f ha, g b, Finset.mem_image_of_mem g hb, different⟩

/-- Without any differing choice, all choices coincide. -/
theorem not_weakChange_iff (former latter : Finset ℚ) :
    ¬ WeakChange former latter ↔ ∀ x ∈ former, ∀ y ∈ latter, x = y := by
  constructor
  · intro noChange x hx y hy
    by_contra different
    exact noChange ⟨x, hx, y, hy, different⟩
  · rintro everyGood ⟨x, hx, y, hy, different⟩
    exact different (everyGood x hx y hy)

end SetOrders

section Optima

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

/-- Decay coordinates of every tied full-grid minimizer. -/
def optimalDecays (surface : Surface s grid) (metric : ClassificationMetric) : Finset ℚ :=
  (surface.gridMinimizers metric).image fun cell => grid.decay cell.2

/-- Learning-rate coordinates of every tied full-grid minimizer. -/
def optimalRates (surface : Surface s grid) (metric : ClassificationMetric) : Finset ℚ :=
  (surface.gridMinimizers metric).image fun cell => grid.learningRate cell.1

theorem mem_optimalDecays_iff (surface : Surface s grid) (metric : ClassificationMetric)
    (x : ℚ) :
    x ∈ optimalDecays surface metric ↔
      ∃ cell, IsMinimizer Finset.univ
        (fun c : Fin rates × Fin decays => surface.rate metric c.1 c.2) cell ∧
        grid.decay cell.2 = x := by
  rw [optimalDecays, Finset.mem_image]
  constructor
  · rintro ⟨cell, member, same⟩
    exact ⟨cell, (mem_minimizers_iff _ _ _).mp member, same⟩
  · rintro ⟨cell, minimal, same⟩
    exact ⟨cell, (mem_minimizers_iff _ _ _).mpr minimal, same⟩

theorem mem_optimalRates_iff (surface : Surface s grid) (metric : ClassificationMetric)
    (x : ℚ) :
    x ∈ optimalRates surface metric ↔
      ∃ cell, IsMinimizer Finset.univ
        (fun c : Fin rates × Fin decays => surface.rate metric c.1 c.2) cell ∧
        grid.learningRate cell.1 = x := by
  rw [optimalRates, Finset.mem_image]
  constructor
  · rintro ⟨cell, member, same⟩
    exact ⟨cell, (mem_minimizers_iff _ _ _).mp member, same⟩
  · rintro ⟨cell, minimal, same⟩
    exact ⟨cell, (mem_minimizers_iff _ _ _).mpr minimal, same⟩

theorem optimalDecays_nonempty_iff (surface : Surface s grid) (metric : ClassificationMetric) :
    (optimalDecays surface metric).Nonempty ↔
      (Finset.univ : Finset (Fin rates × Fin decays)).Nonempty := by
  rw [optimalDecays, Finset.image_nonempty]
  exact minimizers_nonempty_iff _ _

/-- Decay coordinates of tied optima of an experiment at its selected
endpoints; `none` without an eligible checkpoint. -/
def experimentOptimalDecays {k : ℕ} {u : BudgetUnit} {design : Design u k}
    (e : Experiment s design grid) (metric : ClassificationMetric) : Option (Finset ℚ) :=
  e.trySurface.map fun surface => optimalDecays surface metric

theorem experimentOptimalDecays_eq_some_iff {k : ℕ} {u : BudgetUnit} {design : Design u k}
    (e : Experiment s design grid) (metric : ClassificationMetric) (values : Finset ℚ) :
    experimentOptimalDecays e metric = some values ↔
      ∃ h : design.plan.eligible.Nonempty, optimalDecays (e.surface h) metric = values := by
  unfold experimentOptimalDecays Experiment.trySurface
  by_cases h : design.plan.eligible.Nonempty
  · rw [dite_eq_left h, Option.map_some, Option.some.injEq]
    exact ⟨fun same => ⟨h, same⟩, fun ⟨_, same⟩ => same⟩
  · rw [dite_eq_right h, Option.map_none]
    exact ⟨(fun absurdity => by cases absurdity), fun ⟨h', _⟩ => absurd h' h⟩

end Optima

section BudgetOrders

variable {β : Type*} [Fintype β]

/-- Ordered pairs of budgets whose second member has strictly larger horizon. -/
def longerPairs (horizon : β → ℚ) : Finset (β × β) :=
  Finset.univ.filter fun p => horizon p.1 < horizon p.2

/-- Longer-budget pairs whose longer optima lie strongly below the shorter. -/
def strongDecreasePairs (horizon : β → ℚ) (optima : β → Finset ℚ) : Finset (β × β) :=
  (longerPairs horizon).filter fun p => StrongBelow (optima p.2) (optima p.1)

/-- Longer-budget pairs whose longer optima lie weakly below the shorter. -/
def weakDecreasePairs (horizon : β → ℚ) (optima : β → Finset ℚ) : Finset (β × β) :=
  (longerPairs horizon).filter fun p => WeakBelow (optima p.2) (optima p.1)

/-- Longer-budget pairs whose optima change under every choice of tied optima. -/
def strongChangePairs (horizon : β → ℚ) (optima : β → Finset ℚ) : Finset (β × β) :=
  (longerPairs horizon).filter fun p => StrongChange (optima p.1) (optima p.2)

/-- Longer-budget pairs whose optima change under some choice of tied optima. -/
def weakChangePairs (horizon : β → ℚ) (optima : β → Finset ℚ) : Finset (β × β) :=
  (longerPairs horizon).filter fun p => WeakChange (optima p.1) (optima p.2)

/-- The decreasing tendency under every choice of tied optima. -/
def StrongDecrease (horizon : β → ℚ) (optima : β → Finset ℚ) : Prop :=
  ∀ p ∈ longerPairs horizon, StrongBelow (optima p.2) (optima p.1)

/-- The decreasing tendency under some choice of tied optima for each pair. -/
def WeakDecrease (horizon : β → ℚ) (optima : β → Finset ℚ) : Prop :=
  ∀ p ∈ longerPairs horizon, WeakBelow (optima p.2) (optima p.1)

instance decidableStrongDecrease (horizon : β → ℚ) (optima : β → Finset ℚ) :
    Decidable (StrongDecrease horizon optima) :=
  inferInstanceAs (Decidable (∀ p ∈ longerPairs horizon, StrongBelow (optima p.2) (optima p.1)))

instance decidableWeakDecrease (horizon : β → ℚ) (optima : β → Finset ℚ) :
    Decidable (WeakDecrease horizon optima) :=
  inferInstanceAs (Decidable (∀ p ∈ longerPairs horizon, WeakBelow (optima p.2) (optima p.1)))

theorem mem_longerPairs_iff (horizon : β → ℚ) (p : β × β) :
    p ∈ longerPairs horizon ↔ horizon p.1 < horizon p.2 := by
  rw [longerPairs, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

theorem strongDecrease_iff (horizon : β → ℚ) (optima : β → Finset ℚ) :
    StrongDecrease horizon optima ↔ strongDecreasePairs horizon optima = longerPairs horizon := by
  unfold StrongDecrease strongDecreasePairs
  exact Finset.filter_eq_self.symm

theorem weakDecrease_iff (horizon : β → ℚ) (optima : β → Finset ℚ) :
    WeakDecrease horizon optima ↔ weakDecreasePairs horizon optima = longerPairs horizon := by
  unfold WeakDecrease weakDecreasePairs
  exact Finset.filter_eq_self.symm

theorem strongDecreasePairs_subset (horizon : β → ℚ) (optima : β → Finset ℚ) :
    strongDecreasePairs horizon optima ⊆ weakDecreasePairs horizon optima := by
  intro p hp
  obtain ⟨member, strong⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨member, strong.weakBelow⟩

theorem StrongDecrease.weakDecrease {horizon : β → ℚ} {optima : β → Finset ℚ}
    (h : StrongDecrease horizon optima) : WeakDecrease horizon optima :=
  fun p hp => (h p hp).weakBelow

end BudgetOrders

/-- Decay coordinates of tied optima for experiments at several budgets sharing
one budget unit; `none` marks an experiment without an eligible checkpoint. -/
def budgetOptimalDecays {β : Type*} {n classes : ℕ} {s : EvaluationSet n classes}
    {u : BudgetUnit} {k r d : β → ℕ} {design : (b : β) → Design u (k b)}
    {grid : (b : β) → ParameterGrid (r b) (d b)}
    (e : (b : β) → Experiment s (design b) (grid b)) (metric : ClassificationMetric) :
    β → Option (Finset ℚ) :=
  fun b => experimentOptimalDecays (e b) metric

/-- Declared horizons of the experiments at several budgets. -/
def budgetHorizons {β : Type*} {u : BudgetUnit} {k : β → ℕ} (design : (b : β) → Design u (k b)) :
    β → ℚ :=
  fun b => (design b).horizon

/-! ### Possible and guaranteed first-k sets -/

section TopRanks

open EmpiricalConfigurationRanks

variable {n classes rates decays : ℕ} {s : EvaluationSet n classes}
  {grid : ParameterGrid rates decays}

/-- Exact rates of every declared cell as a score table. -/
def surfaceScores (surface : Surface s grid) (metric : ClassificationMetric) :
    Cell rates decays → ℚ :=
  fun cell => surface.rate metric cell.1 cell.2

/-- Cells inside the first k under at least one score-monotone ordering. -/
def topPossible (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ) :
    Finset (Cell rates decays) :=
  possible (surfaceScores surface metric) k

/-- Cells inside the first k under every score-monotone ordering. -/
def topGuaranteed (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ) :
    Finset (Cell rates decays) :=
  guaranteed (surfaceScores surface metric) k

/-- The one-based rank interval of a cell, from its strictly-lower and
no-greater counts. -/
def rankInterval (surface : Surface s grid) (metric : ClassificationMetric)
    (cell : Cell rates decays) : ℕ × ℕ :=
  (lowerCount (surfaceScores surface metric) cell + 1,
    upperCount (surfaceScores surface metric) cell)

theorem mem_topPossible_iff (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ)
    (cell : Cell rates decays) :
    cell ∈ topPossible surface metric k ↔
      ∃ order : EmpiricalConfigurationOrder.Ordering (surfaceScores surface metric),
        EmpiricalConfigurationOrder.position order cell ≤ k :=
  EmpiricalConfigurationOrder.possible_iff_order (surfaceScores surface metric) cell k

theorem mem_topGuaranteed_iff (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ)
    (cell : Cell rates decays) :
    cell ∈ topGuaranteed surface metric k ↔
      ∀ order : EmpiricalConfigurationOrder.Ordering (surfaceScores surface metric),
        EmpiricalConfigurationOrder.position order cell ≤ k :=
  EmpiricalConfigurationOrder.guaranteed_iff_orders (surfaceScores surface metric) cell k

theorem top_boundary_iff (surface : Surface s grid) (metric : ClassificationMetric) (k : ℕ)
    (cell : Cell rates decays) :
    cell ∈ topPossible surface metric k ∧ cell ∉ topGuaranteed surface metric k ↔
      (∃ order : EmpiricalConfigurationOrder.Ordering (surfaceScores surface metric),
          EmpiricalConfigurationOrder.position order cell ≤ k) ∧
        ∃ order : EmpiricalConfigurationOrder.Ordering (surfaceScores surface metric),
          k < EmpiricalConfigurationOrder.position order cell :=
  EmpiricalConfigurationOrder.boundary_iff_orders (surfaceScores surface metric) cell k

theorem topGuaranteed_subset_topPossible (surface : Surface s grid)
    (metric : ClassificationMetric) (k : ℕ) :
    topGuaranteed surface metric k ⊆ topPossible surface metric k :=
  guaranteed_subset_possible (surfaceScores surface metric) k

theorem topPossible_one (surface : Surface s grid) (metric : ClassificationMetric) :
    topPossible surface metric 1 = surface.gridMinimizers metric :=
  possible_one (surfaceScores surface metric)

theorem top_tie_membership (surface : Surface s grid) (metric : ClassificationMetric)
    (a b : Cell rates decays) (same : surface.rate metric a.1 a.2 = surface.rate metric b.1 b.2)
    (k : ℕ) :
    (a ∈ topPossible surface metric k ↔ b ∈ topPossible surface metric k) ∧
      (a ∈ topGuaranteed surface metric k ↔ b ∈ topGuaranteed surface metric k) :=
  tie_membership (surfaceScores surface metric) a b same k

theorem mem_topPossible_iff_rank (surface : Surface s grid) (metric : ClassificationMetric)
    (k : ℕ) (cell : Cell rates decays) :
    cell ∈ topPossible surface metric k ↔ (rankInterval surface metric cell).1 ≤ k := by
  simp only [topPossible, mem_possible, rankInterval]
  exact Nat.lt_iff_add_one_le

theorem mem_topGuaranteed_iff_rank (surface : Surface s grid) (metric : ClassificationMetric)
    (k : ℕ) (cell : Cell rates decays) :
    cell ∈ topGuaranteed surface metric k ↔ (rankInterval surface metric cell).2 ≤ k := by
  simp only [topGuaranteed, mem_guaranteed, rankInterval]

end TopRanks

/-! ### The coordinate witness at printed coordinates -/

/-- Initial learning rate of the printed base cell (Section 4.2 of the paper). -/
def printedBaseRate : ℚ := 1 / 2

/-- Regularization factor of the printed base cell, printed as `1/8*0.001`. -/
def printedBaseDecay : ℚ := 1 / 8 * (1 / 1000)

/-- Number of marked settings named in the same passage. -/
def printedMarkedCount : ℕ := 10

section PrintedCell

/-- The declared index carrying a printed coordinate value, if any. -/
def locate {m : ℕ} (coordinate : Fin m → ℚ) (value : ℚ) : Option (Fin m) :=
  firstIndex (Finset.univ.filter fun i => coordinate i = value)

theorem locate_eq_some_iff {m : ℕ} {coordinate : Fin m → ℚ}
    (injective : Function.Injective coordinate) (value : ℚ) (i : Fin m) :
    locate coordinate value = some i ↔ coordinate i = value := by
  rw [locate, firstIndex_eq_some_iff, Finset.mem_filter]
  constructor
  · rintro ⟨⟨-, same⟩, -⟩
    exact same
  · intro same
    refine ⟨⟨Finset.mem_univ _, same⟩, fun j hj => ?_⟩
    exact le_of_eq (injective ((Finset.mem_filter.mp hj).2.trans same.symm)).symm

theorem locate_eq_none_iff {m : ℕ} (coordinate : Fin m → ℚ) (value : ℚ) :
    locate coordinate value = none ↔ ∀ i, coordinate i ≠ value := by
  rw [locate, firstIndex_eq_none_iff, Finset.filter_eq_empty_iff]
  constructor
  · intro empty i
    exact empty (Finset.mem_univ i)
  · intro different i _
    exact different i

variable {r d : ℕ}

/-- Grid indices of a cell given by printed coordinate values. -/
def locateCell (grid : ParameterGrid r d) (rate decay : ℚ) : Option (Fin r × Fin d) :=
  match locate grid.learningRate rate, locate grid.decay decay with
  | some a, some b => some (a, b)
  | _, _ => none

theorem locateCell_eq_some_iff_locate (grid : ParameterGrid r d) (rate decay : ℚ)
    (cell : Fin r × Fin d) :
    locateCell grid rate decay = some cell ↔
      locate grid.learningRate rate = some cell.1 ∧ locate grid.decay decay = some cell.2 := by
  obtain ⟨a, b⟩ := cell
  unfold locateCell
  cases ha : locate grid.learningRate rate <;> cases hb : locate grid.decay decay <;> simp

theorem locateCell_eq_none_iff_locate (grid : ParameterGrid r d) (rate decay : ℚ) :
    locateCell grid rate decay = none ↔
      locate grid.learningRate rate = none ∨ locate grid.decay decay = none := by
  unfold locateCell
  cases ha : locate grid.learningRate rate <;> cases hb : locate grid.decay decay <;> simp

theorem locateCell_eq_some_iff (grid : ParameterGrid r d) (rate decay : ℚ)
    (cell : Fin r × Fin d) :
    locateCell grid rate decay = some cell ↔
      grid.learningRate cell.1 = rate ∧ grid.decay cell.2 = decay :=
  (locateCell_eq_some_iff_locate grid rate decay cell).trans
    (and_congr (locate_eq_some_iff grid.learningRate_unique rate cell.1)
      (locate_eq_some_iff grid.decay_unique decay cell.2))

theorem locateCell_eq_none_iff (grid : ParameterGrid r d) (rate decay : ℚ) :
    locateCell grid rate decay = none ↔
      (∀ a, grid.learningRate a ≠ rate) ∨ ∀ b, grid.decay b ≠ decay :=
  (locateCell_eq_none_iff_locate grid rate decay).trans
    (or_congr (locate_eq_none_iff grid.learningRate rate) (locate_eq_none_iff grid.decay decay))

variable {n classes k : ℕ} {u : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design u k} {grid : ParameterGrid r d}

/-- The existing coordinate query with both complete declared axes, at the
cell carrying the printed coordinates. -/
def printedCellQuery (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (rate decay : ℚ) : Option (CoordinateQuery s k r d) :=
  (locateCell grid rate decay).map fun cell =>
    coordinateQuery e h metric Finset.univ Finset.univ cell.1 cell.2

/-- The full-axis coordinate check at the printed cell; `none` when a printed
coordinate is not a declared grid value. -/
def printedCellCheck (e : Experiment s design grid) (h : design.plan.eligible.Nonempty)
    (metric : ClassificationMetric) (rate decay : ℚ) : Option Bool :=
  (printedCellQuery e h metric rate decay).map CoordinateQuery.check

theorem printedCellCheck_eq_none_iff (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (rate decay : ℚ) :
    printedCellCheck e h metric rate decay = none ↔ locateCell grid rate decay = none := by
  unfold printedCellCheck printedCellQuery
  rw [Option.map_eq_none_iff, Option.map_eq_none_iff]

/-- A positive answer states the universal reading: every other declared rate
and every other declared decay alone is strictly worse at the printed cell,
and some joint change is strictly better. -/
theorem printedCellCheck_true_iff (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (rate decay : ℚ) :
    printedCellCheck e h metric rate decay = some true ↔
      ∃ a b, grid.learningRate a = rate ∧ grid.decay b = decay ∧
        (∀ a', a' ≠ a → (e.surface h).rate metric a b < (e.surface h).rate metric a' b) ∧
        (∀ b', b' ≠ b → (e.surface h).rate metric a b < (e.surface h).rate metric a b') ∧
        ∃ a', a' ≠ a ∧ ∃ b', b' ≠ b ∧
          (e.surface h).rate metric a' b' < (e.surface h).rate metric a b := by
  unfold printedCellCheck printedCellQuery
  cases located : locateCell grid rate decay with
  | none =>
      rw [Option.map_none, Option.map_none]
      constructor
      · intro absurdity
        cases absurdity
      · rintro ⟨a, b, ha, hb, -⟩
        rcases (locateCell_eq_none_iff grid rate decay).mp located with absent | absent
        · exact absurd ha (absent a)
        · exact absurd hb (absent b)
  | some cell =>
      rw [Option.map_some, Option.map_some, Option.some.injEq, CoordinateQuery.check_iff]
      obtain ⟨ha, hb⟩ := (locateCell_eq_some_iff grid rate decay cell).mp located
      constructor
      · rintro ⟨-, -, rates, decays, a', ha', b', hb', joint⟩
        refine ⟨cell.1, cell.2, ha, hb, ?_, ?_, ?_⟩
        · intro a' different
          exact sub_pos.mp (rates a' (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩))
        · intro b' different
          exact sub_pos.mp (decays b' (Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩))
        · exact ⟨a', (Finset.mem_erase.mp ha').1, b', (Finset.mem_erase.mp hb').1,
            sub_neg.mp joint⟩
      · rintro ⟨a, b, ha', hb', rates, decays, a', different, b', different', joint⟩
        have sameRate : a = cell.1 := grid.learningRate_unique (ha'.trans ha.symm)
        have sameDecay : b = cell.2 := grid.decay_unique (hb'.trans hb.symm)
        subst sameRate
        subst sameDecay
        refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_, ?_, ?_⟩
        · intro a'' member
          exact sub_pos.mpr (rates a'' (Finset.mem_erase.mp member).1)
        · intro b'' member
          exact sub_pos.mpr (decays b'' (Finset.mem_erase.mp member).1)
        · exact ⟨a', Finset.mem_erase.mpr ⟨different, Finset.mem_univ _⟩,
            b', Finset.mem_erase.mpr ⟨different', Finset.mem_univ _⟩, sub_neg.mpr joint⟩

/-- A positive answer also fixes the unique slice optima at the printed cell
and excludes that cell from the full-grid minimizers. -/
theorem printedCellCheck_consequences (e : Experiment s design grid)
    (h : design.plan.eligible.Nonempty) (metric : ClassificationMetric) (rate decay : ℚ)
    (positive : printedCellCheck e h metric rate decay = some true) :
    ∃ a b, grid.learningRate a = rate ∧ grid.decay b = decay ∧
      learningRateMinimizers (e.surface h) metric b = {a} ∧
      (e.surface h).sliceMinimizers metric a = {b} ∧
      (a, b) ∉ (e.surface h).gridMinimizers metric := by
  unfold printedCellCheck printedCellQuery at positive
  cases located : locateCell grid rate decay with
  | none =>
      rw [located, Option.map_none, Option.map_none] at positive
      cases positive
  | some cell =>
      rw [located, Option.map_some, Option.map_some, Option.some.injEq] at positive
      obtain ⟨ha, hb⟩ := (locateCell_eq_some_iff grid rate decay cell).mp located
      exact ⟨cell.1, cell.2, ha, hb,
        (coordinateQuery e h metric Finset.univ Finset.univ cell.1 cell.2).full_grid_consequences
          positive rfl rfl⟩

end PrintedCell

/-! ### The crossing ratio at the error reached at a restart -/

section RestartRatio

variable {n classes kW kR : ℕ} {s : EvaluationSet n classes}
  {planW : CheckpointPlan .epochs kW} {planR : CheckpointPlan .epochs kR}

/-- Target, checkpoints and epoch budgets of the restart comparison. -/
structure RestartCrossing (kW kR : ℕ) where
  target : ℚ
  restart : Fin kR
  restartBudget : ℚ
  crossing : Fin kW
  crossingBudget : ℚ
  deriving DecidableEq, Repr

/-- Epoch-budget ratio of the baseline's first crossing to the restart. -/
def RestartCrossing.factor (q : RestartCrossing kW kR) : ℚ :=
  q.crossingBudget / q.restartBudget

/-- The target is the candidate's error at the declared restart checkpoint;
the baseline's first eligible crossing of that target and both epoch budgets
are reported. `none` when the restart budget is not positive or the baseline
never attains the target. -/
def restartCrossing (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) : Option (RestartCrossing kW kR) :=
  if 0 < planR.budget restart then
    (baseline.firstCrossing metric (candidate.rate metric restart)).map fun j =>
      ⟨candidate.rate metric restart, restart, planR.budget restart, j, planW.budget j⟩
  else none

theorem restartCrossing_eq_some_iff (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) (q : RestartCrossing kW kR) :
    restartCrossing baseline candidate metric restart = some q ↔
      0 < planR.budget restart ∧
        ∃ j, baseline.firstCrossing metric (candidate.rate metric restart) = some j ∧
          q = ⟨candidate.rate metric restart, restart, planR.budget restart, j,
            planW.budget j⟩ := by
  unfold restartCrossing
  by_cases positive : 0 < planR.budget restart
  · rw [ite_eq_left positive, Option.map_eq_some_iff]
    constructor
    · rintro ⟨j, found, rfl⟩
      exact ⟨positive, j, found, rfl⟩
    · rintro ⟨-, j, found, rfl⟩
      exact ⟨j, found, rfl⟩
  · rw [ite_eq_right positive]
    constructor
    · intro absurdity
      cases absurdity
    · rintro ⟨absurdity, -⟩
      exact absurd absurdity positive

/-- The fields of a reported comparison, each tied to the two curves. -/
theorem restartCrossing_fields (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) {q : RestartCrossing kW kR}
    (found : restartCrossing baseline candidate metric restart = some q) :
    q.target = candidate.rate metric restart ∧ q.restart = restart ∧
      q.restartBudget = planR.budget restart ∧ 0 < q.restartBudget ∧
      baseline.firstCrossing metric q.target = some q.crossing ∧
      q.crossingBudget = planW.budget q.crossing := by
  obtain ⟨positive, j, hj, rfl⟩ := (restartCrossing_eq_some_iff _ _ _ _ _).mp found
  exact ⟨rfl, rfl, rfl, positive, hj, rfl⟩

theorem restartCrossing_eq_none_iff (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) :
    restartCrossing baseline candidate metric restart = none ↔
      planR.budget restart ≤ 0 ∨
        ∀ i ∈ planW.eligible, candidate.rate metric restart < baseline.rate metric i := by
  unfold restartCrossing
  by_cases positive : 0 < planR.budget restart
  · rw [ite_eq_left positive, Option.map_eq_none_iff, Curve.firstCrossing_eq_none_iff]
    constructor
    · exact Or.inr
    · rintro (nonpositive | never)
      · exact absurd positive (not_lt.mpr nonpositive)
      · exact never
  · rw [ite_eq_right positive]
    exact ⟨fun _ => Or.inl (not_lt.mp positive), fun _ => rfl⟩

/-- A stated factor is a budget inequality, without any qualitative premise. -/
theorem restartCrossing_factor_iff (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) {q : RestartCrossing kW kR}
    (found : restartCrossing baseline candidate metric restart = some q) (factor : ℚ) :
    factor ≤ q.factor ↔ factor * q.restartBudget ≤ q.crossingBudget := by
  obtain ⟨-, -, -, positive, -, -⟩ := restartCrossing_fields _ _ _ _ found
  exact le_div_iff₀ positive

/-- The baseline crossing is the earliest eligible attainment of the target,
so its budget does not exceed that of any attaining eligible checkpoint. -/
theorem restartCrossing_minimal (baseline : Curve s planW) (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) {q : RestartCrossing kW kR}
    (found : restartCrossing baseline candidate metric restart = some q) :
    q.crossing ∈ planW.eligible ∧ baseline.rate metric q.crossing ≤ q.target ∧
      (∀ j ∈ planW.eligible, j < q.crossing → q.target < baseline.rate metric j) ∧
      ∀ j ∈ planW.eligible, baseline.rate metric j ≤ q.target →
        q.crossingBudget ≤ planW.budget j := by
  obtain ⟨-, -, -, -, hj, hjb⟩ := restartCrossing_fields _ _ _ _ found
  have hit := (Curve.firstCrossing_eq_some_iff _ _ _ _).mp hj
  refine ⟨hit.1, hit.2.1, ?_, ?_⟩
  · intro j hj' before
    by_contra notAbove
    exact (not_le.mpr before) (hit.2.2 j hj' (not_lt.mp notAbove))
  · intro j hj' attained
    rw [hjb]
    exact Curve.firstCrossing_budget_minimal _ _ _ hj hj' attained

/-- The candidate's own first crossing of its restart error lies at or before
the restart, and equals it exactly when no earlier eligible checkpoint already
attains that error. -/
theorem candidate_first_crossing (candidate : Curve s planR) (metric : ClassificationMetric)
    (restart : Fin kR) (eligible : restart ∈ planR.eligible) :
    ∃ r, candidate.firstCrossing metric (candidate.rate metric restart) = some r ∧
      r ≤ restart ∧ planR.budget r ≤ planR.budget restart := by
  have attained : ∃ i ∈ planR.eligible, candidate.rate metric i ≤ candidate.rate metric restart :=
    ⟨restart, eligible, le_rfl⟩
  obtain ⟨r, hr⟩ := (Curve.firstCrossing_exists_iff _ _ _).mpr attained
  have hit := (Curve.firstCrossing_eq_some_iff _ _ _ _).mp hr
  exact ⟨r, hr, hit.2.2 restart eligible le_rfl,
    Curve.firstCrossing_budget_minimal _ _ _ hr eligible le_rfl⟩

theorem candidate_first_crossing_eq_restart_iff (candidate : Curve s planR)
    (metric : ClassificationMetric) (restart : Fin kR) :
    candidate.firstCrossing metric (candidate.rate metric restart) = some restart ↔
      restart ∈ planR.eligible ∧
        ∀ j ∈ planR.eligible, j < restart →
          candidate.rate metric restart < candidate.rate metric j := by
  rw [Curve.firstCrossing_eq_some_iff]
  constructor
  · rintro ⟨eligible, -, earliest⟩
    refine ⟨eligible, fun j hj before => ?_⟩
    by_contra notAbove
    exact (not_le.mpr before) (earliest j hj (not_lt.mp notAbove))
  · rintro ⟨eligible, earlier⟩
    refine ⟨eligible, le_rfl, fun j hj attained => ?_⟩
    by_contra notAfter
    exact (not_lt.mpr attained) (earlier j hj (not_le.mp notAfter))

end RestartRatio

section SelectedRestart

variable {n classes kW kR rW dW rR dR : ℕ} {s : EvaluationSet n classes}
  {designW : Design .epochs kW} {designR : Design .epochs kR}
  {gridW : ParameterGrid rW dW} {gridR : ParameterGrid rR dR}

/-- The restart comparison for one pair of configurations, each required to
be among the tied selected configurations of its experiment. -/
def selectedRestartCrossing (eW : Experiment s designW gridW) (eR : Experiment s designR gridR)
    (hW : designW.plan.eligible.Nonempty) (hR : designR.plan.eligible.Nonempty)
    (configurationMetricW configurationMetricR reportMetric : ClassificationMetric)
    (restart : Fin kR) (cellW : Fin rW × Fin dW) (cellR : Fin rR × Fin dR) :
    Option (RestartCrossing kW kR) :=
  if cellW ∈ (selectedGridSummary eW hW configurationMetricW reportMetric).cells ∧
      cellR ∈ (selectedGridSummary eR hR configurationMetricR reportMetric).cells then
    restartCrossing (eW.curves cellW.1 cellW.2) (eR.curves cellR.1 cellR.2) reportMetric restart
  else none

theorem selectedRestartCrossing_eq_some_iff (eW : Experiment s designW gridW)
    (eR : Experiment s designR gridR) (hW : designW.plan.eligible.Nonempty)
    (hR : designR.plan.eligible.Nonempty)
    (configurationMetricW configurationMetricR reportMetric : ClassificationMetric)
    (restart : Fin kR) (cellW : Fin rW × Fin dW) (cellR : Fin rR × Fin dR)
    (q : RestartCrossing kW kR) :
    selectedRestartCrossing eW eR hW hR configurationMetricW configurationMetricR reportMetric
        restart cellW cellR = some q ↔
      (cellW ∈ (selectedGridSummary eW hW configurationMetricW reportMetric).cells ∧
        cellR ∈ (selectedGridSummary eR hR configurationMetricR reportMetric).cells) ∧
      restartCrossing (eW.curves cellW.1 cellW.2) (eR.curves cellR.1 cellR.2) reportMetric
        restart = some q := by
  unfold selectedRestartCrossing
  by_cases selected : cellW ∈ (selectedGridSummary eW hW configurationMetricW reportMetric).cells ∧
      cellR ∈ (selectedGridSummary eR hR configurationMetricR reportMetric).cells
  · rw [ite_eq_left selected]
    exact ⟨fun found => ⟨selected, found⟩, fun found => found.2⟩
  · rw [ite_eq_right selected]
    exact ⟨(fun absurdity => by cases absurdity), fun found => absurd found.1 selected⟩

end SelectedRestart

end AdamW.TerminalReports
