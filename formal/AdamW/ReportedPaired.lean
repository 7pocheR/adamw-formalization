import AdamW.ExecutionReported
import AdamW.TerminalReports

/-!
Conditional comparisons of paired aggregate readings from a reported figure.
No row is assigned an epoch, run, configuration, smoothing rule, or historical
execution by this interface. Descriptive fields and source locations are opaque;
only the two `Execution.Reading` intervals constrain the exact quantities.
-/

namespace AdamW.ReportedPaired

open AdamW.Execution

/-- Descriptions must be supplied or explicitly left unknown. These strings do
not create a formal measurement meaning or an execution association. -/
structure QuantityMetadata where
  lossSemantics : Option String
  lossMetric : Option String
  lossUnit : Option String
  errorMetric : AdamW.ClassificationMetric
  errorUnit : ReportedUnit
  aggregation : Option String
  selection : Option String
  deriving DecidableEq, Repr

/-- The two readings belong to one reported aggregate item. An optional source
location identifies where it was read, without interpreting the item. -/
structure PairReading where
  loss : Reading
  error : Reading
  source : Option PaperLocation

/-- Full ordered list. The position, rather than the numerical pair, is its
identity, so equal readings at distinct positions remain distinct. -/
structure Series where
  metadata : QuantityMetadata
  readings : List PairReading

/-- A comparison query requires the same typed test-error measure and unit on
both sides. It does not establish equality of the loss quantities or associate
either series with a historical execution; those are separate external tasks. -/
structure ComparisonQuery where
  baseline : Series
  candidate : Series
  sameErrorMetric : baseline.metadata.errorMetric = candidate.metadata.errorMetric
  sameErrorUnit : baseline.metadata.errorUnit = candidate.metadata.errorUnit

abbrev Index (s : Series) := Fin s.readings.length

def Series.reading (s : Series) (i : Index s) : PairReading := s.readings.get i

/-- An exact pair of quantity functions admitted pointwise by the readings.
Constructing such a value does not assert that these were historical outputs. -/
structure ExactValues (s : Series) where
  loss : Index s → ℚ
  error : Index s → ℚ
  admitted : ∀ i, (s.reading i).loss.Admits (loss i) ∧
    (s.reading i).error.Admits (error i)

abbrev PairIndex (baseline candidate : Series) := Index baseline × Index candidate

/-- Least possible absolute difference between two admitted loss values. -/
def minAbsDifference (b c : Reading) : ℚ :=
  max 0 (max (c.lower - b.upper) (b.lower - c.upper))

/-- Greatest possible absolute difference between two admitted loss values. -/
def maxAbsDifference (b c : Reading) : ℚ :=
  max (c.upper - b.lower) (b.upper - c.lower)

theorem minAbsDifference_nonneg (b c : Reading) :
    0 ≤ minAbsDifference b c := le_max_left _ _

theorem minAbsDifference_sound (b c : Reading) (x y : ℚ)
    (hx : b.Admits x) (hy : c.Admits y) :
    minAbsDifference b c ≤ |y - x| := by
  apply max_le
  · exact abs_nonneg _
  · apply max_le
    · exact (show c.lower - b.upper ≤ y - x by linarith [hx.2, hy.1]).trans
        (le_abs_self _)
    · exact (show b.lower - c.upper ≤ -(y - x) by linarith [hx.1, hy.2]).trans
        (neg_le_abs _)

theorem maxAbsDifference_sound (b c : Reading) (x y : ℚ)
    (hx : b.Admits x) (hy : c.Admits y) :
    |y - x| ≤ maxAbsDifference b c := by
  apply abs_le.mpr
  have h₁ : c.upper - b.lower ≤ maxAbsDifference b c := le_max_left _ _
  have h₂ : b.upper - c.lower ≤ maxAbsDifference b c := le_max_right _ _
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The lower bound is attained by admitted endpoint values, or by a common
value when the intervals overlap. This is a local witness for one pair. -/
theorem minAbsDifference_attained (b c : Reading) :
    ∃ x y : ℚ, b.Admits x ∧ c.Admits y ∧
      minAbsDifference b c = |y - x| := by
  by_cases hbc : b.upper < c.lower
  · refine ⟨b.upper, c.lower, ⟨b.lower_le_upper, le_rfl⟩,
      ⟨le_rfl, c.lower_le_upper⟩, ?_⟩
    apply le_antisymm
    · exact minAbsDifference_sound b c _ _
        ⟨b.lower_le_upper, le_rfl⟩ ⟨le_rfl, c.lower_le_upper⟩
    · rw [abs_of_pos (sub_pos.mpr hbc)]
      exact (le_max_left _ _).trans (le_max_right _ _)
  by_cases hcb : c.upper < b.lower
  · refine ⟨b.lower, c.upper, ⟨le_rfl, b.lower_le_upper⟩,
      ⟨c.lower_le_upper, le_rfl⟩, ?_⟩
    apply le_antisymm
    · exact minAbsDifference_sound b c _ _
        ⟨le_rfl, b.lower_le_upper⟩ ⟨c.lower_le_upper, le_rfl⟩
    · rw [abs_of_neg (sub_neg.mpr hcb)]
      have h : b.lower - c.upper ≤ minAbsDifference b c :=
        (le_max_right _ _).trans (le_max_right _ _)
      linarith
  · have h₁ : c.lower ≤ b.upper := le_of_not_gt hbc
    have h₂ : b.lower ≤ c.upper := le_of_not_gt hcb
    let z := max b.lower c.lower
    have hb : b.Admits z :=
      ⟨le_max_left _ _, max_le b.lower_le_upper h₁⟩
    have hc : c.Admits z :=
      ⟨le_max_right _ _, max_le h₂ c.lower_le_upper⟩
    have hzero : minAbsDifference b c = 0 := by
      apply le_antisymm
      · apply max_le
        · exact le_rfl
        · apply max_le <;> linarith
      · exact le_max_left _ _
    refine ⟨z, z, hb, hc, ?_⟩
    simp [hzero]

/-- The upper bound is attained at one of the two opposite endpoint pairs. -/
theorem maxAbsDifference_attained (b c : Reading) :
    ∃ x y : ℚ, b.Admits x ∧ c.Admits y ∧
      maxAbsDifference b c = |y - x| := by
  by_cases h : b.upper - c.lower ≤ c.upper - b.lower
  · refine ⟨b.lower, c.upper, ⟨le_rfl, b.lower_le_upper⟩,
      ⟨c.lower_le_upper, le_rfl⟩, ?_⟩
    apply le_antisymm
    · calc
        maxAbsDifference b c = c.upper - b.lower := max_eq_left h
        _ ≤ |c.upper - b.lower| := le_abs_self _
    · exact (maxAbsDifference_sound b c _ _
        ⟨le_rfl, b.lower_le_upper⟩ ⟨c.lower_le_upper, le_rfl⟩)
  · have h' : c.upper - b.lower ≤ b.upper - c.lower := by
      exact le_of_lt (not_le.mp h)
    refine ⟨b.upper, c.lower, ⟨b.lower_le_upper, le_rfl⟩,
      ⟨le_rfl, c.lower_le_upper⟩, ?_⟩
    apply le_antisymm
    · have habs : b.upper - c.lower ≤ |c.lower - b.upper| := by
        linarith [neg_le_abs (c.lower - b.upper)]
      calc
        maxAbsDifference b c = b.upper - c.lower := max_eq_right h'
        _ ≤ |c.lower - b.upper| := habs
    · exact (maxAbsDifference_sound b c _ _
        ⟨b.lower_le_upper, le_rfl⟩ ⟨le_rfl, c.lower_le_upper⟩)

theorem minAbsDifference_le_maxAbsDifference (b c : Reading) :
    minAbsDifference b c ≤ maxAbsDifference b c := by
  obtain ⟨x, y, hx, hy, heq⟩ := minAbsDifference_attained b c
  rw [heq]
  exact maxAbsDifference_sound b c x y hx hy

/-- Candidate minus baseline error bounds; no direction or significance is
selected by their definition. -/
def errorDifferenceLower (b c : Reading) : ℚ := c.lower - b.upper
def errorDifferenceUpper (b c : Reading) : ℚ := c.upper - b.lower

theorem errorDifference_bounds (b c : Reading) (x y : ℚ)
    (hx : b.Admits x) (hy : c.Admits y) :
    errorDifferenceLower b c ≤ y - x ∧
      y - x ≤ errorDifferenceUpper b c := by
  constructor <;> dsimp [errorDifferenceLower, errorDifferenceUpper] <;>
    linarith [hx.1, hx.2, hy.1, hy.2]

def pairMinLoss (b c : Series) (p : PairIndex b c) : ℚ :=
  minAbsDifference (b.reading p.1).loss (c.reading p.2).loss

def pairMaxLoss (b c : Series) (p : PairIndex b c) : ℚ :=
  maxAbsDifference (b.reading p.1).loss (c.reading p.2).loss

def pairErrorLower (b c : Series) (p : PairIndex b c) : ℚ :=
  errorDifferenceLower (b.reading p.1).error (c.reading p.2).error

def pairErrorUpper (b c : Series) (p : PairIndex b c) : ℚ :=
  errorDifferenceUpper (b.reading p.1).error (c.reading p.2).error

/-- Complete indexed sets at the supplied tolerance. `possible` means a
local admitted choice exists for that pair; it does not assert one joint
assignment realizing all possible pairs simultaneously. -/
def possiblyMatched (b c : Series) (tolerance : ℚ) : Finset (PairIndex b c) :=
  TerminalReports.atMost Finset.univ (pairMinLoss b c) tolerance

def robustlyMatched (b c : Series) (tolerance : ℚ) : Finset (PairIndex b c) :=
  TerminalReports.atMost Finset.univ (pairMaxLoss b c) tolerance

def actualMatched (b c : Series) (be : ExactValues b) (ce : ExactValues c)
    (tolerance : ℚ) : Finset (PairIndex b c) :=
  TerminalReports.atMost Finset.univ
    (fun p => |ce.loss p.2 - be.loss p.1|) tolerance

@[simp] theorem mem_possiblyMatched_iff (b c : Series) (tolerance : ℚ)
    (p : PairIndex b c) :
    p ∈ possiblyMatched b c tolerance ↔ pairMinLoss b c p ≤ tolerance := by
  simp [possiblyMatched, TerminalReports.mem_atMost_iff]

@[simp] theorem mem_robustlyMatched_iff (b c : Series) (tolerance : ℚ)
    (p : PairIndex b c) :
    p ∈ robustlyMatched b c tolerance ↔ pairMaxLoss b c p ≤ tolerance := by
  simp [robustlyMatched, TerminalReports.mem_atMost_iff]

@[simp] theorem mem_actualMatched_iff (b c : Series)
    (be : ExactValues b) (ce : ExactValues c) (tolerance : ℚ)
    (p : PairIndex b c) :
    p ∈ actualMatched b c be ce tolerance ↔
      |ce.loss p.2 - be.loss p.1| ≤ tolerance := by
  simp [actualMatched, TerminalReports.mem_atMost_iff]

theorem pair_bounds (b c : Series) (be : ExactValues b) (ce : ExactValues c)
    (p : PairIndex b c) :
    pairMinLoss b c p ≤ |ce.loss p.2 - be.loss p.1| ∧
    |ce.loss p.2 - be.loss p.1| ≤ pairMaxLoss b c p ∧
    pairErrorLower b c p ≤ ce.error p.2 - be.error p.1 ∧
    ce.error p.2 - be.error p.1 ≤ pairErrorUpper b c p := by
  have hb := be.admitted p.1
  have hc := ce.admitted p.2
  exact ⟨minAbsDifference_sound _ _ _ _ hb.1 hc.1,
    maxAbsDifference_sound _ _ _ _ hb.1 hc.1,
    (errorDifference_bounds _ _ _ _ hb.2 hc.2).1,
    (errorDifference_bounds _ _ _ _ hb.2 hc.2).2⟩

theorem matched_inclusions (b c : Series) (be : ExactValues b) (ce : ExactValues c)
    (tolerance : ℚ) :
    robustlyMatched b c tolerance ⊆ actualMatched b c be ce tolerance ∧
    actualMatched b c be ce tolerance ⊆ possiblyMatched b c tolerance := by
  constructor
  · intro p hp
    exact (mem_actualMatched_iff _ _ _ _ _ _).mpr
      ((pair_bounds b c be ce p).2.1.trans
        ((mem_robustlyMatched_iff _ _ _ _).mp hp))
  · intro p hp
    exact (mem_possiblyMatched_iff _ _ _ _).mpr
      ((pair_bounds b c be ce p).1.trans
        ((mem_actualMatched_iff _ _ _ _ _ _).mp hp))

/-- `possiblyMatched` has a local exact witness for each included index pair.
The theorem makes no joint-attainability assertion about the entire set. -/
theorem possiblyMatched_iff_local (b c : Series) (tolerance : ℚ)
    (p : PairIndex b c) :
    p ∈ possiblyMatched b c tolerance ↔
      ∃ x y : ℚ, (b.reading p.1).loss.Admits x ∧
        (c.reading p.2).loss.Admits y ∧ |y - x| ≤ tolerance := by
  constructor
  · intro hp
    obtain ⟨x, y, hx, hy, heq⟩ :=
      minAbsDifference_attained (b.reading p.1).loss (c.reading p.2).loss
    exact ⟨x, y, hx, hy,
      heq ▸ ((mem_possiblyMatched_iff _ _ _ _).mp hp)⟩
  · rintro ⟨x, y, hx, hy, htol⟩
    exact (mem_possiblyMatched_iff _ _ _ _).mpr
      ((minAbsDifference_sound _ _ x y hx hy).trans htol)

theorem possiblyMatched_negative (b c : Series) (tolerance : ℚ)
    (h : tolerance < 0) : possiblyMatched b c tolerance = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨p, hp⟩
  have hp' := (mem_possiblyMatched_iff _ _ _ _).mp hp
  have hn := minAbsDifference_nonneg (b.reading p.1).loss (c.reading p.2).loss
  exact (not_le.mpr (lt_of_lt_of_le h hn)) hp'

theorem actualMatched_negative (b c : Series) (be : ExactValues b) (ce : ExactValues c)
    (tolerance : ℚ) (h : tolerance < 0) : actualMatched b c be ce tolerance = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨p, hp⟩
  have hpossible := (matched_inclusions b c be ce tolerance).2 hp
  simp [possiblyMatched_negative b c tolerance h] at hpossible

theorem robustlyMatched_negative (b c : Series) (tolerance : ℚ)
    (h : tolerance < 0) : robustlyMatched b c tolerance = ∅ := by
  rw [← Finset.not_nonempty_iff_eq_empty]
  rintro ⟨p, hp⟩
  have hmax := (mem_robustlyMatched_iff _ _ _ _).mp hp
  have hmin : pairMinLoss b c p ≤ pairMaxLoss b c p :=
    minAbsDifference_le_maxAbsDifference _ _
  have hn : 0 ≤ pairMinLoss b c p := minAbsDifference_nonneg _ _
  linarith

theorem actualMatched_zero (b c : Series) (be : ExactValues b) (ce : ExactValues c)
    (p : PairIndex b c) :
    p ∈ actualMatched b c be ce 0 ↔ ce.loss p.2 = be.loss p.1 := by
  simp [mem_actualMatched_iff, abs_nonpos_iff, sub_eq_zero]

theorem possiblyMatched_mono (b c : Series) {small large : ℚ} (h : small ≤ large) :
    possiblyMatched b c small ⊆ possiblyMatched b c large :=
  TerminalReports.atMost_mono _ _ h

theorem robustlyMatched_mono (b c : Series) {small large : ℚ} (h : small ≤ large) :
    robustlyMatched b c small ⊆ robustlyMatched b c large :=
  TerminalReports.atMost_mono _ _ h

/-! The following query entry points enforce typed metric/unit agreement. The
underlying interval arithmetic remains generic and independent of that premise. -/

def ComparisonQuery.possible (q : ComparisonQuery) (tolerance : ℚ) :
    Finset (PairIndex q.baseline q.candidate) :=
  possiblyMatched q.baseline q.candidate tolerance

def ComparisonQuery.robust (q : ComparisonQuery) (tolerance : ℚ) :
    Finset (PairIndex q.baseline q.candidate) :=
  robustlyMatched q.baseline q.candidate tolerance

def ComparisonQuery.actual (q : ComparisonQuery)
    (be : ExactValues q.baseline) (ce : ExactValues q.candidate)
    (tolerance : ℚ) : Finset (PairIndex q.baseline q.candidate) :=
  actualMatched q.baseline q.candidate be ce tolerance

theorem ComparisonQuery.inclusions (q : ComparisonQuery)
    (be : ExactValues q.baseline) (ce : ExactValues q.candidate)
    (tolerance : ℚ) :
    q.robust tolerance ⊆ q.actual be ce tolerance ∧
    q.actual be ce tolerance ⊆ q.possible tolerance :=
  matched_inclusions q.baseline q.candidate be ce tolerance

/-! A separate projection of existing raw-record comparison sides. It does not
associate a projected index with any `Series` item. The caller must supply and
justify any such correspondence, including the meaning of loss and error. -/

def comparisonSideValues {n classes r d k : ℕ} {s : AdamW.EvaluationSet n classes}
    (side : MatchedLoss.ComparisonSide s r d k)
    (metric : AdamW.ClassificationMetric)
    (unit : ReportedUnit)
    (i : MatchedLoss.ObservationIndex r d k) : ℚ × ℚ :=
  (side.data.loss i,
    unit.scale * (ExperimentDesign.reportAt
      (side.data.toExperiment.curves i.1 i.2.1) metric i.2.2).rate)

theorem comparisonSideValues_preserve_pair
    {n classes rB dB kB rC dC kC : ℕ}
    {s : AdamW.EvaluationSet n classes}
    (baseline : MatchedLoss.ComparisonSide s rB dB kB)
    (candidate : MatchedLoss.ComparisonSide s rC dC kC)
    (metric : AdamW.ClassificationMetric)
    (unit : ReportedUnit)
    (p : MatchedLoss.ObservationIndex rB dB kB ×
      MatchedLoss.ObservationIndex rC dC kC) :
    (comparisonSideValues baseline metric unit p.1).1 =
        (MatchedLoss.pairReport baseline candidate metric p).baselineLoss ∧
    (comparisonSideValues baseline metric unit p.1).2 =
        unit.scale * (MatchedLoss.pairReport baseline candidate metric p).baselineTest.rate ∧
    (comparisonSideValues candidate metric unit p.2).1 =
        (MatchedLoss.pairReport baseline candidate metric p).candidateLoss ∧
    (comparisonSideValues candidate metric unit p.2).2 =
        unit.scale * (MatchedLoss.pairReport baseline candidate metric p).candidateTest.rate ∧
    (comparisonSideValues candidate metric unit p.2).1 -
        (comparisonSideValues baseline metric unit p.1).1 =
        MatchedLoss.lossGap baseline candidate p ∧
    (comparisonSideValues candidate metric unit p.2).2 -
        (comparisonSideValues baseline metric unit p.1).2 =
        unit.scale * (MatchedLoss.pairReport baseline candidate metric p).testDifference := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, ?_⟩
  dsimp [comparisonSideValues, MatchedLoss.pairReport]
  ring

/-- A selected index in a supplied `ComparisonSide` is linked to one item in
a reading list only by an explicit index map and pointwise interval proofs.
This is a conditional transport; it neither constructs historical data nor
deduces an association from a source string. Existing error rates are fractions
and are multiplied by the declared unit's scale for the reading. -/
structure SideProjection {n classes r d k : ℕ}
    {s : AdamW.EvaluationSet n classes}
    (reported : Series) (side : MatchedLoss.ComparisonSide s r d k)
    (metric : AdamW.ClassificationMetric) (unit : ReportedUnit) where
  sourceIndex : Index reported → MatchedLoss.ObservationIndex r d k
  metricMatches : reported.metadata.errorMetric = metric
  unitMatches : reported.metadata.errorUnit = unit
  readingsAdmit : ∀ i,
    (reported.reading i).loss.Admits
      (comparisonSideValues side metric unit (sourceIndex i)).1 ∧
    (reported.reading i).error.Admits
      (comparisonSideValues side metric unit (sourceIndex i)).2

def SideProjection.exact {n classes r d k : ℕ}
    {s : AdamW.EvaluationSet n classes}
    {reported : Series} {side : MatchedLoss.ComparisonSide s r d k}
    {metric : AdamW.ClassificationMetric} {unit : ReportedUnit}
    (projection : SideProjection reported side metric unit) : ExactValues reported where
  loss := fun i => (comparisonSideValues side metric unit (projection.sourceIndex i)).1
  error := fun i => (comparisonSideValues side metric unit (projection.sourceIndex i)).2
  admitted := projection.readingsAdmit

def queryOfProjections
    {n classes rB dB kB rC dC kC : ℕ}
    {s : AdamW.EvaluationSet n classes}
    {baseline candidate : Series}
    {sideB : MatchedLoss.ComparisonSide s rB dB kB}
    {sideC : MatchedLoss.ComparisonSide s rC dC kC}
    {metric : AdamW.ClassificationMetric} {unit : ReportedUnit}
    (pb : SideProjection baseline sideB metric unit)
    (pc : SideProjection candidate sideC metric unit) : ComparisonQuery where
  baseline := baseline
  candidate := candidate
  sameErrorMetric := pb.metricMatches.trans pc.metricMatches.symm
  sameErrorUnit := pb.unitMatches.trans pc.unitMatches.symm

theorem projected_actual_iff_matchedPairs
    {n classes rB dB kB rC dC kC : ℕ}
    {s : AdamW.EvaluationSet n classes}
    {baseline candidate : Series}
    {sideB : MatchedLoss.ComparisonSide s rB dB kB}
    {sideC : MatchedLoss.ComparisonSide s rC dC kC}
    {metric : AdamW.ClassificationMetric} {unit : ReportedUnit}
    (pb : SideProjection baseline sideB metric unit)
    (pc : SideProjection candidate sideC metric unit)
    (tolerance : ℚ) (p : PairIndex baseline candidate)
    (hb : pb.sourceIndex p.1 ∈ MatchedLoss.eligibleIndices sideB)
    (hc : pc.sourceIndex p.2 ∈ MatchedLoss.eligibleIndices sideC) :
    p ∈ (queryOfProjections pb pc).actual pb.exact pc.exact tolerance ↔
      (pb.sourceIndex p.1, pc.sourceIndex p.2) ∈
        MatchedLoss.matchedPairs sideB sideC tolerance := by
  change p ∈ actualMatched baseline candidate pb.exact pc.exact tolerance ↔ _
  rw [mem_actualMatched_iff, MatchedLoss.mem_matchedPairs_iff]
  simp [SideProjection.exact, comparisonSideValues, hb, hc]

theorem projected_error_difference_eq_pairReport
    {n classes rB dB kB rC dC kC : ℕ}
    {s : AdamW.EvaluationSet n classes}
    {baseline candidate : Series}
    {sideB : MatchedLoss.ComparisonSide s rB dB kB}
    {sideC : MatchedLoss.ComparisonSide s rC dC kC}
    {metric : AdamW.ClassificationMetric} {unit : ReportedUnit}
    (pb : SideProjection baseline sideB metric unit)
    (pc : SideProjection candidate sideC metric unit)
    (p : PairIndex baseline candidate) :
    pc.exact.error p.2 - pb.exact.error p.1 =
      unit.scale * (MatchedLoss.pairReport sideB sideC metric
        (pb.sourceIndex p.1, pc.sourceIndex p.2)).testDifference := by
  dsimp [SideProjection.exact, comparisonSideValues, MatchedLoss.pairReport]
  ring

end AdamW.ReportedPaired
