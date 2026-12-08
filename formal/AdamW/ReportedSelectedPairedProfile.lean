import AdamW.ReportedSelectedPairedData

/-! Real-valued finite profiles over every supplied index. No interpolation,
centre ordering, chosen tolerance or historical completeness is required. -/

namespace AdamW.ReportedSelectedPairedProfile

open AdamW.ReportedSelectedPairedData AdamW.ReportedPairedMeaning

noncomputable section

section Minimum

variable {α : Type*}

def minimum (s : Finset α) (f : α → ℝ) (h : s.Nonempty) : ℝ := by
  classical
  exact (s.image f).min' (h.image f)

def minimumValue (s : Finset α) (f : α → ℝ) : Option ℝ := by
  classical
  exact if h : s.Nonempty then some (minimum s f h) else none

theorem minimum_le (s : Finset α) (f : α → ℝ) (h : s.Nonempty)
    {i : α} (hi : i ∈ s) : minimum s f h ≤ f i := by
  classical
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem f hi)

theorem minimum_attained (s : Finset α) (f : α → ℝ) (h : s.Nonempty) :
    ∃ i ∈ s, f i = minimum s f h := by
  classical
  exact Finset.mem_image.mp (Finset.min'_mem _ (h.image f))

theorem minimumValue_eq_some_iff (s : Finset α) (f : α → ℝ) (v : ℝ) :
    minimumValue s f = some v ↔
      ∃ i ∈ s, f i = v ∧ ∀ j ∈ s, v ≤ f j := by
  classical
  by_cases h : s.Nonempty
  · simp only [minimumValue, dite_eq_left h, Option.some.injEq]
    constructor
    · intro eq
      obtain ⟨i, hi, hv⟩ := minimum_attained s f h
      refine ⟨i, hi, hv.trans eq, ?_⟩
      intro j hj
      rw [← eq]
      exact minimum_le s f h hj
    · rintro ⟨i, hi, hv, least⟩
      apply le_antisymm
      · rw [← hv]
        exact minimum_le s f h hi
      · obtain ⟨j, hj, eq⟩ := minimum_attained s f h
        rw [← eq]
        exact least j hj
  · simp only [minimumValue, dite_eq_right h, reduceCtorEq, false_iff]
    rintro ⟨i, hi, _⟩
    exact h ⟨i, hi⟩

theorem minimumValue_eq_none_iff (s : Finset α) (f : α → ℝ) :
    minimumValue s f = none ↔ s = ∅ := by
  classical
  simp [minimumValue, Finset.not_nonempty_iff_eq_empty]

def atMost (s : Finset α) (f : α → ℝ) (t : ℝ) : Finset α := by
  classical
  exact s.filter fun i => f i ≤ t

theorem mem_atMost (s : Finset α) (f : α → ℝ) (t : ℝ) (i : α) :
    i ∈ atMost s f t ↔ i ∈ s ∧ f i ≤ t := by
  classical
  exact Finset.mem_filter

/-- Empty matches fail the left conjunct. An empty bad set imposes no upper
restriction; the option minimum never assigns a default numerical value. -/
theorem atMost_all_iff (s : Finset α) (f : α → ℝ) (good : α → Prop)
    [DecidablePred good] (t : ℝ) :
    ((atMost s f t).Nonempty ∧ ∀ i ∈ atMost s f t, good i) ↔
      (∃ d, minimumValue s f = some d ∧ d ≤ t) ∧
      ∀ b, minimumValue (s.filter fun i => ¬ good i) f = some b → t < b := by
  classical
  constructor
  · rintro ⟨⟨i, hi⟩, every⟩
    obtain ⟨member, close⟩ := (mem_atMost s f t i).mp hi
    have ne : s.Nonempty := ⟨i, member⟩
    refine ⟨⟨minimum s f ne, ?_, (minimum_le s f ne member).trans close⟩, ?_⟩
    · simp only [minimumValue, dite_eq_left ne]
    · intro b hb
      obtain ⟨j, hj, eq, _⟩ := (minimumValue_eq_some_iff _ _ _).mp hb
      obtain ⟨js, bad⟩ := Finset.mem_filter.mp hj
      by_contra notAbove
      apply bad (every j ((mem_atMost s f t j).mpr ⟨js, ?_⟩))
      rw [eq]
      exact not_lt.mp notAbove
  · rintro ⟨⟨d, hd, below⟩, upper⟩
    obtain ⟨i, hi, eq, _⟩ := (minimumValue_eq_some_iff _ _ _).mp hd
    refine ⟨⟨i, (mem_atMost s f t i).mpr ⟨hi, ?_⟩⟩, ?_⟩
    · rw [eq]
      exact below
    · intro j hj
      obtain ⟨js, close⟩ := (mem_atMost s f t j).mp hj
      by_contra bad
      have member : j ∈ s.filter fun i => ¬ good i :=
        Finset.mem_filter.mpr ⟨js, bad⟩
      have ne : (s.filter fun i => ¬ good i).Nonempty := ⟨j, member⟩
      have eqb : minimumValue (s.filter fun i => ¬ good i) f =
          some (minimum (s.filter fun i => ¬ good i) f ne) := by
        simp only [minimumValue, dite_eq_left ne]
      have above := upper _ eqb
      have least := minimum_le _ f ne member
      linarith

end Minimum

section Profile

variable {n k : ℕ} {b : Fin n → Mark} {c : Fin k → Mark}

def distance (q : Realization b c) (loss : ℝ → ℝ) (p : Fin n × Fin k) : ℝ :=
  |loss (q.c p.2).x - loss (q.b p.1).x|

def matchedPairs (q : Realization b c) (loss : ℝ → ℝ) (t : ℝ) : Finset (Fin n × Fin k) :=
  atMost Finset.univ (distance q loss) t

def firstMatch (q : Realization b c) (loss : ℝ → ℝ) : Option ℝ :=
  minimumValue Finset.univ (distance q loss)

def firstNonImproving (q : Realization b c) (loss : ℝ → ℝ) : Option ℝ :=
  minimumValue (Finset.univ.filter fun p : Fin n × Fin k =>
    ¬ (q.c p.2).error < (q.b p.1).error) (distance q loss)

def AllImprove (q : Realization b c) (loss : ℝ → ℝ) (t : ℝ) : Prop :=
  (matchedPairs q loss t).Nonempty ∧
    ∀ p ∈ matchedPairs q loss t, (q.c p.2).error < (q.b p.1).error

theorem all_tolerances (q : Realization b c) (loss : ℝ → ℝ) (t : ℝ) :
    AllImprove q loss t ↔
      (∃ d, firstMatch q loss = some d ∧ d ≤ t) ∧
      ∀ beta, firstNonImproving q loss = some beta → t < beta := by
  unfold AllImprove matchedPairs firstMatch firstNonImproving
  exact atMost_all_iff (Finset.univ : Finset (Fin n × Fin k))
    (distance q loss) (fun p => (q.c p.2).error < (q.b p.1).error) t

theorem firstMatch_attained (q : Realization b c) (loss : ℝ → ℝ)
    (hn : 0 < n) (hk : 0 < k) :
    ∃ d, firstMatch q loss = some d ∧ 0 ≤ d ∧
      ∃ p : Fin n × Fin k, distance q loss p = d := by
  have ne : (Finset.univ : Finset (Fin n × Fin k)).Nonempty :=
    ⟨(⟨0, hn⟩, ⟨0, hk⟩), Finset.mem_univ _⟩
  obtain ⟨p, hp, eq⟩ := minimum_attained Finset.univ (distance q loss) ne
  refine ⟨minimum Finset.univ (distance q loss) ne, ?_, ?_, p, eq⟩
  · simp only [firstMatch, minimumValue, dite_eq_left ne]
  · rw [← eq]
    exact abs_nonneg _

theorem firstMatch_le_distance (q : Realization b c) (loss : ℝ → ℝ)
    (p : Fin n × Fin k) :
    ∃ d, firstMatch q loss = some d ∧ d ≤ distance q loss p := by
  have ne : (Finset.univ : Finset (Fin n × Fin k)).Nonempty :=
    ⟨p, Finset.mem_univ p⟩
  refine ⟨minimum Finset.univ (distance q loss) ne, ?_, ?_⟩
  · simp only [firstMatch, minimumValue, dite_eq_left ne]
  · exact minimum_le Finset.univ (distance q loss) ne (Finset.mem_univ p)

theorem firstNonImproving_attained (q : Realization b c) (loss : ℝ → ℝ)
    (beta : ℝ) (hb : firstNonImproving q loss = some beta) :
    ∃ p : Fin n × Fin k,
      ¬ (q.c p.2).error < (q.b p.1).error ∧ distance q loss p = beta := by
  classical
  change minimumValue
    (Finset.univ.filter fun p : Fin n × Fin k => ¬ (q.c p.2).error < (q.b p.1).error)
    (distance q loss) = some beta at hb
  obtain ⟨p, hp, eq, _⟩ := (minimumValue_eq_some_iff
    (Finset.univ.filter fun p : Fin n × Fin k => ¬ (q.c p.2).error < (q.b p.1).error)
    (distance q loss) beta).mp hb
  exact ⟨p, (Finset.mem_filter.mp hp).2, eq⟩

theorem adverse_pair_excludes (q : Realization b c) (loss : ℝ → ℝ) (t : ℝ)
    (p : Fin n × Fin k) (close : distance q loss p ≤ t)
    (bad : (q.b p.1).error ≤ (q.c p.2).error) :
    ¬ AllImprove q loss t := by
  intro h
  have member : p ∈ matchedPairs q loss t :=
    (mem_atMost _ _ _ _).mpr ⟨Finset.mem_univ _, close⟩
  exact (not_lt.mpr bad) (h.2 p member)

/-- This necessary test uses the same decreasing ordinate for both marks.
Independent marginal error intervals do not justify this restriction. -/
theorem nonImproving_implies_possible_bad (q : Realization b c) (p : Fin n × Fin k)
    (bad : (q.b p.1).error ≤ (q.c p.2).error) :
    (c p.2).yLower ≤ (b p.1).yUpper := by
  have order : (q.c p.2).y ≤ (q.b p.1).y := by
    by_contra h
    have strict := q.decreasing (lt_of_not_ge h)
    rw [← q.candidate_error p.2, ← q.baseline_error p.1] at strict
    exact (not_lt.mpr bad) strict
  have bounds : ((c p.2).yLower : ℝ) ≤ ((b p.1).yUpper : ℝ) :=
    (q.c p.2).y_bounds.1.trans (order.trans (q.b p.1).y_bounds.2)
  exact Rat.cast_le.mp bounds

/-- Pointwise source/layer/selection attribution is separate from coverage.
The reportedSelected relation must be interpreted as the source's attribution,
not as a predicate encoding the desired between-method comparison. -/
structure AnnotatedMeaning {Record Configuration : Type*}
    (m : Measurement Record ℝ) (settingOf : Record → Setting Configuration)
    (sourceOf : Record → AdamW.Execution.PaperLocation) (filledLayer : Record → Prop)
    (reportedSelected : AdamW.Execution.PaperLocation → Setting Configuration → Prop)
    (source : AdamW.Execution.PaperLocation) (metric : AdamW.ClassificationMetric)
    (q : Realization b c) (loss : ℝ → ℝ) where
  baseline : Fin n → Record
  candidate : Fin k → Record
  baselineSetting : Configuration
  candidateSetting : Configuration
  baseline_method : ∀ i, settingOf (baseline i) = (.adam, baselineSetting)
  candidate_method : ∀ j, settingOf (candidate j) = (.adamw, candidateSetting)
  baseline_source : ∀ i, sourceOf (baseline i) = source
  candidate_source : ∀ j, sourceOf (candidate j) = source
  baseline_layer : ∀ i, filledLayer (baseline i)
  candidate_layer : ∀ j, filledLayer (candidate j)
  baseline_selected : reportedSelected source (.adam, baselineSetting)
  candidate_selected : reportedSelected source (.adamw, candidateSetting)
  metric_eq : m.errorMetric = metric
  percent : m.errorUnit = .percent
  baseline_loss : ∀ i, m.loss (baseline i) = loss (q.b i).x
  candidate_loss : ∀ j, m.loss (candidate j) = loss (q.c j).x
  baseline_error : ∀ i, m.error (baseline i) = (q.b i).error
  candidate_error : ∀ j, m.error (candidate j) = (q.c j).error

/-- Coverage is not a field of AnnotatedMeaning and is never inferred from
the array length or repeated coordinates. -/
def Covers {Record : Type*} (baseline : Fin n → Record) (candidate : Fin k → Record)
    (selectedRecord : Record → Prop) : Prop :=
  ∀ r, selectedRecord r → (∃ i, baseline i = r) ∨ ∃ j, candidate j = r

theorem measured_profile {Record Configuration : Type*}
    (m : Measurement Record ℝ) (settingOf : Record → Setting Configuration)
    (sourceOf : Record → AdamW.Execution.PaperLocation) (filledLayer : Record → Prop)
    (reportedSelected : AdamW.Execution.PaperLocation → Setting Configuration → Prop)
    (source : AdamW.Execution.PaperLocation) (metric : AdamW.ClassificationMetric)
    (q : Realization b c) (loss : ℝ → ℝ)
    (a : AnnotatedMeaning m settingOf sourceOf filledLayer reportedSelected source metric q loss)
    (t : ℝ) :
    ((matchedPairs q loss t).Nonempty ∧ ∀ p ∈ matchedPairs q loss t,
      m.error (a.candidate p.2) < m.error (a.baseline p.1)) ↔
      (∃ d, firstMatch q loss = some d ∧ d ≤ t) ∧
      ∀ beta, firstNonImproving q loss = some beta → t < beta := by
  simpa only [a.baseline_error, a.candidate_error, AllImprove] using all_tolerances q loss t

theorem measured_distance {Record Configuration : Type*}
    (m : Measurement Record ℝ) (settingOf : Record → Setting Configuration)
    (sourceOf : Record → AdamW.Execution.PaperLocation) (filledLayer : Record → Prop)
    (reportedSelected : AdamW.Execution.PaperLocation → Setting Configuration → Prop)
    (source : AdamW.Execution.PaperLocation) (metric : AdamW.ClassificationMetric)
    (q : Realization b c) (loss : ℝ → ℝ)
    (a : AnnotatedMeaning m settingOf sourceOf filledLayer reportedSelected source metric q loss)
    (p : Fin n × Fin k) :
    |m.loss (a.candidate p.2) - m.loss (a.baseline p.1)| = distance q loss p := by
  rw [a.candidate_loss, a.baseline_loss]
  rfl

end Profile

theorem cifar_all_tolerances (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (t : ℝ) :
    AllImprove q a.loss t ↔
      (∃ d, firstMatch q a.loss = some d ∧ d ≤ t) ∧
      ∀ beta, firstNonImproving q a.loss = some beta → t < beta :=
  all_tolerances q a.loss t

theorem imageNet_all_tolerances (q : Realization imageNetAdam imageNetAdamW)
    (a : ImageNetCalibration) (t : ℝ) :
    AllImprove q a.loss t ↔
      (∃ d, firstMatch q a.loss = some d ∧ d ≤ t) ∧
      ∀ beta, firstNonImproving q a.loss = some beta → t < beta :=
  all_tolerances q a.loss t

/-- Common-origin uncertainty scales the whole difference. Independently
enclosing the two exponentials would discard this dependence. -/
theorem exp_difference_bound (s origin o l u x y : ℝ) (hs : 0 ≤ s)
    (ho : o ≤ origin) (hx : l ≤ x ∧ x ≤ u) (hy : l ≤ y ∧ y ≤ u) :
    |Real.exp (s * (y - origin)) - Real.exp (s * (x - origin))| ≤
      Real.exp (s * (u - o)) - Real.exp (s * (l - o)) := by
  have exl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.1 o) hs)
  have exu := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.2 o) hs)
  have eyl := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.1 o) hs)
  have eyu := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hy.2 o) hs)
  have bound : |Real.exp (s * (y - o)) - Real.exp (s * (x - o))| ≤
      Real.exp (s * (u - o)) - Real.exp (s * (l - o)) :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have nonneg : 0 ≤ Real.exp (s * (u - o)) - Real.exp (s * (l - o)) := by
    linarith
  have factor : Real.exp (s * (o - origin)) ≤ 1 := by
    have h : s * (o - origin) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr ho)
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr h
  have ex : Real.exp (s * (x - origin)) =
      Real.exp (s * (o - origin)) * Real.exp (s * (x - o)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have ey : Real.exp (s * (y - origin)) =
      Real.exp (s * (o - origin)) * Real.exp (s * (y - o)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [ey, ex, ← mul_sub, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact (mul_le_mul_of_nonneg_left bound (Real.exp_pos _).le).trans
    (by nlinarith)

private theorem imageNetAdam_37 :
    imageNetAdam 37 = ⟨1147, 533, 4, 27465 / 1174, 13815 / 587⟩ := by
  decide +kernel

private theorem imageNetAdam_53 :
    imageNetAdam 53 = ⟨1413, 146, 6, 16620 / 587, 33465 / 1174⟩ := by
  decide +kernel

private theorem imageNetAdamW_21 :
    imageNetAdamW 21 = ⟨1148, 579, 4, 26775 / 1174, 13470 / 587⟩ := by
  decide +kernel

private theorem imageNetAdamW_36 :
    imageNetAdamW 36 = ⟨1413, 96, 6, 16995 / 587, 34215 / 1174⟩ := by
  decide +kernel

private theorem cifarAdam_0 :
    cifarAdam 0 = ⟨523, 874, 4, 167 / 47, 4197 / 1175⟩ := by
  decide +kernel

private theorem cifarAdam_7 :
    cifarAdam 7 = ⟨633, 877, 4, 4169 / 1175, 4191 / 1175⟩ := by
  decide +kernel

private theorem cifarAdamW_15 :
    cifarAdamW 15 = ⟨526, 1067, 4, 3789 / 1175, 3811 / 1175⟩ := by
  decide +kernel

private theorem cifarAdamW_40 :
    cifarAdamW 40 = ⟨981, 869, 4, 837 / 235, 4207 / 1175⟩ := by
  decide +kernel

theorem imageNet_favorable_witness (q : Realization imageNetAdam imageNetAdamW)
    (a : ImageNetCalibration) :
    (q.c 21).error - (q.b 37).error ≤ -(525 / 1174 : ℝ) ∧
    distance q a.loss (37, 21) ≤ Real.exp (988 * a.slope) - Real.exp (979 * a.slope) := by
  constructor
  · have hb := (q.b 37).error_bounds.1
    have hc := (q.c 21).error_bounds.2
    norm_num [imageNetAdam_37, imageNetAdamW_21] at hb hc
    linarith
  · have hb := (q.b 37).x_bounds
    have hc := (q.c 21).x_bounds
    norm_num [imageNetAdam_37, imageNetAdamW_21, Mark.xLower, Mark.xUpper] at hb hc
    have h := exp_difference_bound a.slope a.origin 164 1143 1152
      (q.b 37).x (q.c 21).x a.positive.le a.origin_bounds.1
      ⟨hb.1, by linarith⟩ ⟨by linarith, hc.2⟩
    simpa only [distance, ImageNetCalibration.loss,
      show (1152 : ℝ) - 164 = 988 by norm_num,
      show (1143 : ℝ) - 164 = 979 by norm_num, mul_comm] using h

theorem imageNet_adverse_witness (q : Realization imageNetAdam imageNetAdamW)
    (a : ImageNetCalibration) :
    (525 / 1174 : ℝ) ≤ (q.c 36).error - (q.b 53).error ∧
    distance q a.loss (53, 36) ≤ Real.exp (1255 * a.slope) - Real.exp (1243 * a.slope) := by
  constructor
  · have hb := (q.b 53).error_bounds.2
    have hc := (q.c 36).error_bounds.1
    norm_num [imageNetAdam_53, imageNetAdamW_36] at hb hc
    linarith
  · have hb := (q.b 53).x_bounds
    have hc := (q.c 36).x_bounds
    norm_num [imageNetAdam_53, imageNetAdamW_36, Mark.xLower, Mark.xUpper] at hb hc
    have h := exp_difference_bound a.slope a.origin 164 1407 1419
      (q.b 53).x (q.c 36).x a.positive.le a.origin_bounds.1 hb hc
    simpa only [distance, ImageNetCalibration.loss,
      show (1419 : ℝ) - 164 = 1255 by norm_num,
      show (1407 : ℝ) - 164 = 1243 by norm_num, mul_comm] using h

theorem imageNet_large_tolerance_not_all (q : Realization imageNetAdam imageNetAdamW)
    (a : ImageNetCalibration) (t : ℝ)
    (large : Real.exp (1255 * a.slope) - Real.exp (1243 * a.slope) ≤ t) :
    ¬ AllImprove q a.loss t := by
  obtain ⟨margin, close⟩ := imageNet_adverse_witness q a
  exact adverse_pair_excludes q a.loss t (53, 36) (close.trans large) (by linarith)

theorem exp_abs_sub_eq (s b x y : ℝ) (hs : 0 ≤ s) :
    |Real.exp (s * y + b) - Real.exp (s * x + b)| =
      Real.exp (s * min x y + b) * (Real.exp (s * |y - x|) - 1) := by
  by_cases h : x ≤ y
  · have order : Real.exp (s * x + b) ≤ Real.exp (s * y + b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [min_eq_left h, abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr order)]
    have eq : Real.exp (s * y + b) =
        Real.exp (s * x + b) * Real.exp (s * (y - x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [eq]
    ring
  · have h' : y ≤ x := (not_le.mp h).le
    have order : Real.exp (s * y + b) ≤ Real.exp (s * x + b) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [min_eq_right h', abs_of_nonpos (sub_nonpos.mpr h'),
      abs_of_nonpos (sub_nonpos.mpr order)]
    have eq : Real.exp (s * x + b) =
        Real.exp (s * y + b) * Real.exp (s * -(y - x)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [eq]
    ring

/-- The source review's first-match upper bound, without decimal evaluation. -/
def cifarU : ℝ :=
  Real.exp (Real.log 10 * (-4 - 16 * (3 / 1094))) *
    (Real.exp (Real.log 10 * (11 * (3 / 1088))) - 1)

theorem cifar_first_witness_bound (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) : distance q a.loss (0, 15) ≤ cifarU := by
  have hb := (q.b 0).x_bounds
  have hc := (q.c 15).x_bounds
  norm_num [cifarAdam_0, cifarAdamW_15, Mark.xLower, Mark.xUpper] at hb hc
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have amin := a.slope_bounds.1
  have amax := a.slope_bounds.2
  have small : min (q.b 0).x (q.c 15).x - a.origin ≤ -16 := by
    have h := min_le_left (q.b 0).x (q.c 15).x
    linarith [a.origin_bounds.1]
  have logBound : Real.log 10 *
      (-4 + a.slope * (min (q.b 0).x (q.c 15).x - a.origin)) ≤
      Real.log 10 * (-4 - 16 * (3 / 1094)) := by
    apply mul_le_mul_of_nonneg_left _ logpos.le
    have h := mul_le_mul_of_nonneg_left small a.positive.le
    nlinarith
  have gap : |(q.c 15).x - (q.b 0).x| ≤ 11 :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have exponent : (Real.log 10 * a.slope) * |(q.c 15).x - (q.b 0).x| ≤
      Real.log 10 * (11 * (3 / 1088)) := by
    have h := mul_le_mul_of_nonneg_left gap a.positive.le
    have h' : a.slope * |(q.c 15).x - (q.b 0).x| ≤ 11 * (3 / 1088) := by
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h' logpos.le]
  have identity : distance q a.loss (0, 15) =
      Real.exp (Real.log 10 *
        (-4 + a.slope * (min (q.b 0).x (q.c 15).x - a.origin))) *
      (Real.exp ((Real.log 10 * a.slope) * |(q.c 15).x - (q.b 0).x|) - 1) := by
    have h := exp_abs_sub_eq (Real.log 10 * a.slope)
      (Real.log 10 * (-4 - a.slope * a.origin)) (q.b 0).x (q.c 15).x
      (mul_nonneg logpos.le a.positive.le)
    have normalize (z : ℝ) : (Real.log 10 * a.slope) * z +
        Real.log 10 * (-4 - a.slope * a.origin) =
        Real.log 10 * (-4 + a.slope * (z - a.origin)) := by ring
    simpa only [distance, CifarCalibration.loss, normalize] using h
  rw [identity]
  apply mul_le_mul (Real.exp_le_exp.mpr logBound)
    (sub_le_sub_right (Real.exp_le_exp.mpr exponent) 1)
  · have h : 0 ≤ (Real.log 10 * a.slope) * |(q.c 15).x - (q.b 0).x| :=
      mul_nonneg (mul_nonneg logpos.le a.positive.le) (abs_nonneg _)
    have hexp := Real.exp_le_exp.mpr h
    simp only [Real.exp_zero] at hexp
    exact sub_nonneg.mpr hexp
  · exact (Real.exp_pos _).le

theorem cifar_firstMatch_le_U (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) :
    ∃ d, firstMatch q a.loss = some d ∧ d ≤ cifarU := by
  obtain ⟨d, hd, least⟩ := firstMatch_le_distance q a.loss (0, 15)
  exact ⟨d, hd, least.trans (cifar_first_witness_bound q a)⟩


/-- Exact conservative lower endpoint. It is not asserted to be the minimum
of the sharper pairwise bounds in the independent source reading. -/
def cifarLowerBound : ℝ :=
  Real.exp (-4 * Real.log 10) *
    (Real.exp (Real.log 10 * (12 * (3 / 1094))) - 1)

theorem cifar_pixel_bounds (q : Realization cifarAdam cifarAdamW)
    (i : Fin 61) (j : Fin 68) :
    (cifarLowerPixel i j : ℝ) ≤ min (q.b i).x (q.c j).x ∧
      (cifarPixelGap i j : ℝ) ≤ |(q.c j).x - (q.b i).x| := by
  constructor
  · have hb : (cifarLowerPixel i j : ℝ) ≤ ((cifarAdam i).xLower : ℝ) :=
      Rat.cast_le.mpr (min_le_left _ _)
    have hc : (cifarLowerPixel i j : ℝ) ≤ ((cifarAdamW j).xLower : ℝ) :=
      Rat.cast_le.mpr (min_le_right _ _)
    exact le_min (hb.trans (q.b i).x_bounds.1) (hc.trans (q.c j).x_bounds.1)
  · dsimp [cifarPixelGap]
    rw [Rat.cast_max, Rat.cast_sub, Rat.cast_sub]
    apply max_le
    · have h := neg_le_abs ((q.c j).x - (q.b i).x)
      linarith [(q.b i).x_bounds.1, (q.c j).x_bounds.2]
    · have h := le_abs_self ((q.c j).x - (q.b i).x)
      linarith [(q.c j).x_bounds.1, (q.b i).x_bounds.2]

theorem cifar_distance_factorization (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (p : Fin 61 × Fin 68) :
    distance q a.loss p =
      Real.exp (Real.log 10 *
        (-4 + a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin))) *
      (Real.exp ((Real.log 10 * a.slope) *
        |(q.c p.2).x - (q.b p.1).x|) - 1) := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h := exp_abs_sub_eq (Real.log 10 * a.slope)
    (Real.log 10 * (-4 - a.slope * a.origin)) (q.b p.1).x (q.c p.2).x
    (mul_nonneg logpos.le a.positive.le)
  have normalize (z : ℝ) : (Real.log 10 * a.slope) * z +
      Real.log 10 * (-4 - a.slope * a.origin) =
      Real.log 10 * (-4 + a.slope * (z - a.origin)) := by ring
  simpa only [distance, CifarCalibration.loss, normalize] using h

theorem cifar_distance_lower_of_bounds (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (p : Fin 61 × Fin 68) (v g : ℝ)
    (logBound : v ≤ -4 + a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin))
    (gap : g ≤ |(q.c p.2).x - (q.b p.1).x|) (hg : 0 ≤ g) :
    Real.exp (Real.log 10 * v) *
      (Real.exp (Real.log 10 * ((3 / 1094) * g)) - 1) ≤ distance q a.loss p := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have product := mul_le_mul a.slope_bounds.1 gap hg a.positive.le
  have exponent : Real.log 10 * ((3 / 1094) * g) ≤
      (Real.log 10 * a.slope) * |(q.c p.2).x - (q.b p.1).x| := by
    nlinarith [mul_le_mul_of_nonneg_left product logpos.le]
  rw [cifar_distance_factorization]
  apply mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left logBound logpos.le))
    (sub_le_sub_right (Real.exp_le_exp.mpr exponent) 1)
  · have h : 0 ≤ Real.log 10 * ((3 / 1094) * g) :=
      mul_nonneg logpos.le (mul_nonneg (by norm_num) hg)
    have he := Real.exp_le_exp.mpr h
    simp only [Real.exp_zero] at he
    exact sub_nonneg.mpr he
  · exact (Real.exp_pos _).le

theorem ten_exp_sub_le (t : ℝ) :
    10 * (Real.exp t - 1) ≤ Real.exp (10 * t) - 1 := by
  have h := one_add_mul_sub_le_pow
    (show (-1 : ℝ) ≤ Real.exp t by linarith [Real.exp_pos t]) 10
  rw [← Real.exp_nat_mul] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith

theorem exp_four_sub_le (t : ℝ) (ht : 0 ≤ t) (h3 : 3 * t ≤ Real.log 10) :
    Real.exp (4 * t) - 1 ≤ 40 * (Real.exp t - 1) := by
  have one : 1 ≤ Real.exp t := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
  have h1 : Real.exp t ≤ 10 := by
    have h := Real.exp_le_exp.mpr (show t ≤ Real.log 10 by linarith)
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 10)] using h
  have h2 : Real.exp (2 * t) ≤ 10 := by
    have h := Real.exp_le_exp.mpr (show 2 * t ≤ Real.log 10 by linarith)
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 10)] using h
  have h3' : Real.exp (3 * t) ≤ 10 := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 10)] using Real.exp_le_exp.mpr h3
  have sum : 1 + Real.exp t + Real.exp (2 * t) + Real.exp (3 * t) ≤ 40 := by
    linarith
  calc
    Real.exp (4 * t) - 1 =
        (Real.exp t - 1) * (1 + Real.exp t + Real.exp (2 * t) + Real.exp (3 * t)) := by
      have e4 : Real.exp (4 * t) = Real.exp t ^ 4 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul t 4
      have e2 : Real.exp (2 * t) = Real.exp t ^ 2 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul t 2
      have e3 : Real.exp (3 * t) = Real.exp t ^ 3 := by
        simpa only [Nat.cast_ofNat] using Real.exp_nat_mul t 3
      rw [e4, e2, e3]
      ring
    _ ≤ (Real.exp t - 1) * 40 :=
      mul_le_mul_of_nonneg_left sum (sub_nonneg.mpr one)
    _ = 40 * (Real.exp t - 1) := by ring

theorem cifar_lower_case_low :
    cifarLowerBound ≤ Real.exp (Real.log 10 * (-5)) *
      (Real.exp (Real.log 10 * ((3 / 1094) * 120)) - 1) := by
  have scale : Real.exp (-4 * Real.log 10) =
      10 * Real.exp (Real.log 10 * (-5)) := by
    calc
      Real.exp (-4 * Real.log 10) =
          Real.exp (Real.log 10 * (-5)) * Real.exp (Real.log 10) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = 10 * Real.exp (Real.log 10 * (-5)) := by
        rw [Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        ring
  have exponent : Real.log 10 * ((3 / 1094) * 120) =
      10 * (Real.log 10 * (12 * (3 / 1094))) := by ring
  have h := mul_le_mul_of_nonneg_left
    (ten_exp_sub_le (Real.log 10 * (12 * (3 / 1094))))
    (Real.exp_pos (Real.log 10 * (-5))).le
  unfold cifarLowerBound
  rw [scale, exponent]
  nlinarith

theorem cifar_lower_case_high :
    cifarLowerBound ≤ Real.exp (Real.log 10 * (-2)) *
      (Real.exp (Real.log 10 * ((3 / 1094) * 3)) - 1) := by
  let t : ℝ := Real.log 10 * ((3 / 1094) * 3)
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h3 : 3 * t ≤ Real.log 10 := by dsimp [t]; nlinarith
  have factor := exp_four_sub_le t ht h3
  have scale : Real.exp (Real.log 10 * (-2)) = 100 * Real.exp (-4 * Real.log 10) := by
    calc
      Real.exp (Real.log 10 * (-2)) =
          Real.exp (-4 * Real.log 10) * Real.exp (2 * Real.log 10) := by
        rw [← Real.exp_add]
        congr 1
        ring
      _ = 100 * Real.exp (-4 * Real.log 10) := by
        have e2 : Real.exp (2 * Real.log 10) = Real.exp (Real.log 10) ^ 2 := by
          simpa only [Nat.cast_ofNat] using Real.exp_nat_mul (Real.log 10) 2
        rw [e2, Real.exp_log (by norm_num : (0 : ℝ) < 10)]
        ring
  have exponent : Real.log 10 * (12 * (3 / 1094)) = 4 * t := by dsimp [t]; ring
  have one : 1 ≤ Real.exp t := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr ht
  have h := mul_le_mul_of_nonneg_left factor (Real.exp_pos (-4 * Real.log 10)).le
  have nonneg := mul_nonneg (Real.exp_pos (-4 * Real.log 10)).le (sub_nonneg.mpr one)
  unfold cifarLowerBound
  rw [scale, exponent]
  change Real.exp (-4 * Real.log 10) * (Real.exp (4 * t) - 1) ≤
    100 * Real.exp (-4 * Real.log 10) * (Real.exp t - 1)
  nlinarith

/-- The shared ordinate restricts which pairs require a distance lower bound;
the rational certificate then covers every such pair in the full product. -/
theorem cifar_nonImproving_distance_lower (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (p : Fin 61 × Fin 68)
    (bad : (q.b p.1).error ≤ (q.c p.2).error) :
    cifarLowerBound ≤ distance q a.loss p := by
  have test := nonImproving_implies_possible_bad q p bad
  have cases := cifar_possible_bad_certificate p.1 p.2 test
  obtain ⟨center, gap⟩ := cifar_pixel_bounds q p.1 p.2
  rcases cases with low | middle | high
  · have hz : (519 : ℝ) ≤ (cifarLowerPixel p.1 p.2 : ℝ) := by exact_mod_cast low.1
    have hg : (120 : ℝ) ≤ (cifarPixelGap p.1 p.2 : ℝ) := by exact_mod_cast low.2
    have shift : (-27 : ℝ) ≤ min (q.b p.1).x (q.c p.2).x - a.origin := by
      linarith [a.origin_bounds.2]
    have product := mul_le_mul_of_nonneg_left shift a.positive.le
    have logBound : (-5 : ℝ) ≤ -4 +
        a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin) := by
      nlinarith [a.slope_bounds.2]
    exact cifar_lower_case_low.trans
      (cifar_distance_lower_of_bounds q a p (-5) 120 logBound (hg.trans gap) (by norm_num))
  · have hz : (546 : ℝ) ≤ (cifarLowerPixel p.1 p.2 : ℝ) := by exact_mod_cast middle.1
    have hg : (12 : ℝ) ≤ (cifarPixelGap p.1 p.2 : ℝ) := by exact_mod_cast middle.2
    have shift : 0 ≤ min (q.b p.1).x (q.c p.2).x - a.origin := by
      linarith [a.origin_bounds.2]
    have logBound : (-4 : ℝ) ≤ -4 +
        a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin) := by
      nlinarith [mul_nonneg a.positive.le shift]
    have h := cifar_distance_lower_of_bounds q a p (-4) 12 logBound
      (hg.trans gap) (by norm_num)
    simpa only [cifarLowerBound, mul_comm] using h
  · have hz : (1276 : ℝ) ≤ (cifarLowerPixel p.1 p.2 : ℝ) := by exact_mod_cast high.1
    have hg : (3 : ℝ) ≤ (cifarPixelGap p.1 p.2 : ℝ) := by exact_mod_cast high.2
    have shift : (730 : ℝ) ≤ min (q.b p.1).x (q.c p.2).x - a.origin := by
      linarith [a.origin_bounds.2]
    have product := mul_le_mul_of_nonneg_left shift a.positive.le
    have logBound : (-2 : ℝ) ≤ -4 +
        a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin) := by
      nlinarith [a.slope_bounds.1]
    exact cifar_lower_case_high.trans
      (cifar_distance_lower_of_bounds q a p (-2) 3 logBound (hg.trans gap) (by norm_num))

theorem cifar_U_lt_lowerBound : cifarU < cifarLowerBound := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have logBound : Real.exp (Real.log 10 * (-4 - 16 * (3 / 1094))) ≤
      Real.exp (-4 * Real.log 10) :=
    Real.exp_le_exp.mpr (by nlinarith)
  have gapnonneg : 0 ≤ Real.exp (Real.log 10 * (11 * (3 / 1088))) - 1 := by
    have he := Real.exp_le_exp.mpr
      (show 0 ≤ Real.log 10 * (11 * (3 / 1088)) by positivity)
    simp only [Real.exp_zero] at he
    exact sub_nonneg.mpr he
  have gapstrict : Real.exp (Real.log 10 * (11 * (3 / 1088))) - 1 <
      Real.exp (Real.log 10 * (12 * (3 / 1094))) - 1 := by
    apply sub_lt_sub_right
    exact Real.exp_lt_exp.mpr (by nlinarith)
  exact (mul_le_mul_of_nonneg_right logBound gapnonneg).trans_lt
    (mul_lt_mul_of_pos_left gapstrict (Real.exp_pos _))

theorem cifar_U_pos : 0 < cifarU := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have exponent : 0 < Real.log 10 * (11 * (3 / 1088)) := by positivity
  have h := Real.exp_lt_exp.mpr exponent
  simp only [Real.exp_zero] at h
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr h)

theorem cifar_lowerBound_pos : 0 < cifarLowerBound := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have exponent : 0 < Real.log 10 * (12 * (3 / 1094)) := by positivity
  have h := Real.exp_lt_exp.mpr exponent
  simp only [Real.exp_zero] at h
  exact mul_pos (Real.exp_pos _) (sub_pos.mpr h)

theorem cifar_firstNonImproving_ge_lowerBound (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (beta : ℝ) (hb : firstNonImproving q a.loss = some beta) :
    cifarLowerBound ≤ beta := by
  obtain ⟨p, bad, eq⟩ := firstNonImproving_attained q a.loss beta hb
  have h := cifar_nonImproving_distance_lower q a p (not_lt.mp bad)
  rwa [eq] at h

/-- Every tolerance in this exact nonempty interval works uniformly over all
admitted centres and both shared calibrations on the full 4148-pair support. -/
theorem cifar_uniform_interval (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (t : ℝ) (lower : cifarU ≤ t) (upper : t < cifarLowerBound) :
    AllImprove q a.loss t := by
  apply (cifar_all_tolerances q a t).mpr
  obtain ⟨d, hd, bound⟩ := cifar_firstMatch_le_U q a
  refine ⟨⟨d, hd, bound.trans lower⟩, ?_⟩
  intro beta hb
  exact upper.trans_le (cifar_firstNonImproving_ge_lowerBound q a beta hb)

theorem cifar_uniform_interval_nonempty (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) :
    ∃ t : ℝ, cifarU ≤ t ∧ t < cifarLowerBound ∧ AllImprove q a.loss t :=
  ⟨cifarU, le_rfl, cifar_U_lt_lowerBound,
    cifar_uniform_interval q a cifarU le_rfl cifar_U_lt_lowerBound⟩


theorem cifar_distance_upper_of_bounds (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (p : Fin 61 × Fin 68) (v g : ℝ)
    (logBound : -4 + a.slope * (min (q.b p.1).x (q.c p.2).x - a.origin) ≤ v)
    (gap : |(q.c p.2).x - (q.b p.1).x| ≤ g) :
    distance q a.loss p ≤ Real.exp (Real.log 10 * v) *
      (Real.exp (Real.log 10 * ((3 / 1088) * g)) - 1) := by
  have logpos : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have product := mul_le_mul a.slope_bounds.2 gap (abs_nonneg _) (by norm_num)
  have exponent : (Real.log 10 * a.slope) * |(q.c p.2).x - (q.b p.1).x| ≤
      Real.log 10 * ((3 / 1088) * g) := by
    nlinarith [mul_le_mul_of_nonneg_left product logpos.le]
  rw [cifar_distance_factorization]
  apply mul_le_mul
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left logBound logpos.le))
    (sub_le_sub_right (Real.exp_le_exp.mpr exponent) 1)
  · have h : 0 ≤ (Real.log 10 * a.slope) * |(q.c p.2).x - (q.b p.1).x| :=
      mul_nonneg (mul_nonneg logpos.le a.positive.le) (abs_nonneg _)
    have he := Real.exp_le_exp.mpr h
    simp only [Real.exp_zero] at he
    exact sub_nonneg.mpr he
  · exact (Real.exp_pos _).le

def cifarH : ℝ :=
  Real.exp (Real.log 10 * (-4 + 94 * (3 / 1088))) *
    (Real.exp (Real.log 10 * (356 * (3 / 1088))) - 1)

/-- Non-improvement uses the common decreasing ordinate, including the allowed
equality at the touching y endpoints. Independent marginal error bounds would
not suffice for this witness. -/
theorem cifar_adverse_witness (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) :
    (q.b 7).error ≤ (q.c 40).error ∧ distance q a.loss (7, 40) ≤ cifarH := by
  constructor
  · have hb := (q.b 7).y_bounds
    have hc := (q.c 40).y_bounds
    norm_num [cifarAdam_7, cifarAdamW_40, Mark.yLower, Mark.yUpper] at hb hc
    have order : (q.c 40).y ≤ (q.b 7).y := by linarith
    have h := q.decreasing.antitone order
    rwa [← q.baseline_error 7, ← q.candidate_error 40] at h
  · have hb := (q.b 7).x_bounds
    have hc := (q.c 40).x_bounds
    norm_num [cifarAdam_7, cifarAdamW_40, Mark.xLower, Mark.xUpper] at hb hc
    have shift : min (q.b 7).x (q.c 40).x - a.origin ≤ 94 := by
      have h := min_le_left (q.b 7).x (q.c 40).x
      linarith [a.origin_bounds.1]
    have product := mul_le_mul_of_nonneg_left shift a.positive.le
    have logBound : -4 + a.slope * (min (q.b 7).x (q.c 40).x - a.origin) ≤
        -4 + 94 * (3 / 1088) := by nlinarith [a.slope_bounds.2]
    have gap : |(q.c 40).x - (q.b 7).x| ≤ 356 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    simpa only [cifarH, mul_comm] using
      cifar_distance_upper_of_bounds q a (7, 40) (-4 + 94 * (3 / 1088)) 356 logBound gap

theorem cifar_large_tolerance_not_all (q : Realization cifarAdam cifarAdamW)
    (a : CifarCalibration) (t : ℝ) (large : cifarH ≤ t) :
    ¬ AllImprove q a.loss t := by
  obtain ⟨bad, close⟩ := cifar_adverse_witness q a
  exact adverse_pair_excludes q a.loss t (7, 40) (close.trans large) bad

theorem cifar_measured_uniform_interval {Record Configuration : Type*}
    (m : Measurement Record ℝ) (settingOf : Record → Setting Configuration)
    (sourceOf : Record → AdamW.Execution.PaperLocation) (filledLayer : Record → Prop)
    (reportedSelected : AdamW.Execution.PaperLocation → Setting Configuration → Prop)
    (q : Realization cifarAdam cifarAdamW) (a : CifarCalibration)
    (meaning : AnnotatedMeaning m settingOf sourceOf filledLayer reportedSelected
      cifarSource .top1 q a.loss)
    (t : ℝ) (lower : cifarU ≤ t) (upper : t < cifarLowerBound) :
    (matchedPairs q a.loss t).Nonempty ∧ ∀ p ∈ matchedPairs q a.loss t,
      m.error (meaning.candidate p.2) < m.error (meaning.baseline p.1) := by
  exact (measured_profile m settingOf sourceOf filledLayer reportedSelected
    cifarSource .top1 q a.loss meaning t).mpr
      ((cifar_all_tolerances q a t).mp (cifar_uniform_interval q a t lower upper))

end

end AdamW.ReportedSelectedPairedProfile

