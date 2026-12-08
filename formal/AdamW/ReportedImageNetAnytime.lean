import AdamW.ReportedImageNetAnytimeData
import AdamW.TerminalReports
import Mathlib.Data.Real.Basic

/-!
Conditional Figure 4 ImageNet deductions from completed-epoch observations.
Every epoch 1 through 150 is eligible. Errors are exact rational percentages;
assigned pixel rows and their common calibration are real. In particular no
rationality restriction is placed on the geometric reading uncertainty.

`Admitted` states the center enclosures and the unsmoothed correspondence of
those centers to supplied per-epoch quantities. These are observation premises,
not a reconstruction or authentication of the historical records. The separate
`ReportedAssociation` identifies complete eligible record families with those
quantities. Neither structure supplies a desired order or first attainment.
-/

namespace AdamW.ReportedImageNetAnytime

open ExperimentComparisons TerminalReports

/-- The complete positive completed-epoch domain, including unread later epochs. -/
abbrev Epoch := Fin 150

def completedEpoch (i : Epoch) : ℕ := i.val + 1

def budget (i : Epoch) : ℚ := completedEpoch i

def prefixIndex (i : Fin 65) : Epoch := ⟨i.val, by omega⟩

theorem completedEpoch_bounds (i : Epoch) :
    1 ≤ completedEpoch i ∧ completedEpoch i ≤ 150 := by
  have := i.isLt
  dsimp [completedEpoch]
  omega

theorem budget_pos (i : Epoch) : 0 < budget i := by
  change (0 : ℚ) < (completedEpoch i : ℚ)
  exact_mod_cast (show 0 < completedEpoch i from by
    have := (completedEpoch_bounds i).1
    omega)

theorem budget_mono {i j : Epoch} (h : i ≤ j) : budget i ≤ budget j := by
  change (completedEpoch i : ℚ) ≤ (completedEpoch j : ℚ)
  exact_mod_cast (show completedEpoch i ≤ completedEpoch j from by
    change i.val ≤ j.val at h
    dsimp [completedEpoch]
    omega)

structure Calibration where
  left : ℝ
  right : ℝ
  top : ℝ
  bottom : ℝ

def Calibration.Admitted (c : Calibration) : Prop :=
  (83 ≤ c.left ∧ c.left ≤ 85) ∧
  (810 ≤ c.right ∧ c.right ≤ 812) ∧
  (10 ≤ c.top ∧ c.top ≤ 12) ∧
  (604 ≤ c.bottom ∧ c.bottom ≤ 607)

noncomputable def Calibration.x (c : Calibration) (i : Epoch) : ℝ :=
  c.left + (completedEpoch i : ℝ) * (c.right - c.left) / 150

noncomputable def Calibration.error (c : Calibration) (row : ℝ) : ℝ :=
  15 + 20 * (c.bottom - row) / (c.bottom - c.top)

theorem Calibration.height_bounds (c : Calibration) (h : c.Admitted) :
    592 ≤ c.bottom - c.top ∧ c.bottom - c.top ≤ 597 := by
  rcases h with ⟨hl, hr, ht, hb⟩
  constructor <;> linarith

/-- Both axis endpoints vary together in each assigned affine calibration. -/
theorem Calibration.x_bounds (c : Calibration) (h : c.Admitted) (i : Epoch) :
    83 + (completedEpoch i : ℝ) * 727 / 150 ≤ c.x i ∧
    c.x i ≤ 85 + (completedEpoch i : ℝ) * 727 / 150 := by
  rcases h with ⟨hl, hr, ht, hb⟩
  have hn : (0 : ℝ) ≤ completedEpoch i := by positivity
  have hn150 : (completedEpoch i : ℝ) ≤ 150 := by
    exact_mod_cast (completedEpoch_bounds i).2
  have h1 := mul_nonneg (sub_nonneg.mpr hl.1) (sub_nonneg.mpr hn150)
  have h2 := mul_nonneg (sub_nonneg.mpr hr.1) hn
  have h3 := mul_nonneg (sub_nonneg.mpr hl.2) (sub_nonneg.mpr hn150)
  have h4 := mul_nonneg (sub_nonneg.mpr hr.2) hn
  dsimp [Calibration.x]
  constructor <;> nlinarith

/-- Raw marker x boxes and integer eligibility identify 10, 30, 70 and 150.
The wider previously reported budget intervals are not used in this proof. -/
theorem marker_integer_identification (c : Calibration) (h : c.Admitted)
    (j : Fin 4) (i : Epoch)
    (hx : (Data.markerXLower j : ℝ) ≤ c.x i ∧
      c.x i ≤ (Data.markerXUpper j : ℝ)) :
    completedEpoch i = Data.markerEpoch j := by
  have hb := c.x_bounds h i
  have h150 := (completedEpoch_bounds i).2
  fin_cases j
  · norm_num [Data.markerXLower, Data.markerXUpper, Data.markerEpoch] at hx ⊢
    have hlo : (9 : ℝ) < completedEpoch i := by nlinarith [hb.2]
    have hhi : (completedEpoch i : ℝ) < 11 := by nlinarith [hb.1]
    have hlo' : 9 < completedEpoch i := by exact_mod_cast hlo
    have hhi' : completedEpoch i < 11 := by exact_mod_cast hhi
    omega
  · norm_num [Data.markerXLower, Data.markerXUpper, Data.markerEpoch] at hx ⊢
    have hlo : (29 : ℝ) < completedEpoch i := by nlinarith [hb.2]
    have hhi : (completedEpoch i : ℝ) < 31 := by nlinarith [hb.1]
    have hlo' : 29 < completedEpoch i := by exact_mod_cast hlo
    have hhi' : completedEpoch i < 31 := by exact_mod_cast hhi
    omega
  · norm_num [Data.markerXLower, Data.markerXUpper, Data.markerEpoch] at hx ⊢
    have hlo : (69 : ℝ) < completedEpoch i := by nlinarith [hb.2]
    have hhi : (completedEpoch i : ℝ) < 71 := by nlinarith [hb.1]
    have hlo' : 69 < completedEpoch i := by exact_mod_cast hlo
    have hhi' : completedEpoch i < 71 := by exact_mod_cast hhi
    omega
  · norm_num [Data.markerXLower, Data.markerXUpper, Data.markerEpoch] at hx ⊢
    have hlo : (149 : ℝ) < completedEpoch i := by nlinarith [hb.2]
    have hlo' : 149 < completedEpoch i := by exact_mod_cast hlo
    omega

/-- A common calibration retains more information than independent error boxes. -/
theorem Calibration.error_gap (c : Calibration) (h : c.Admitted)
    (y z gap : ℝ) (hgap : 0 ≤ gap) (hrows : y + gap ≤ z) :
    20 * gap / 597 ≤ c.error y - c.error z := by
  have hh := c.height_bounds h
  have hp : 0 < c.bottom - c.top := by linarith
  have heq : c.error y - c.error z =
      20 * (z - y) / (c.bottom - c.top) := by
    unfold Calibration.error
    ring
  rw [heq]
  apply (le_div_iff₀ hp).mpr
  have hc : 0 ≤ 20 * gap / 597 := by positivity
  have hm := mul_le_mul_of_nonneg_left hh.2 hc
  nlinarith

theorem Calibration.error_antitone (c : Calibration) (h : c.Admitted)
    {y z : ℝ} (hyz : y ≤ z) : c.error z ≤ c.error y := by
  have hg := c.error_gap h y z 0 (by norm_num) (by simpa using hyz)
  linarith

structure Display where
  calibration : Calibration
  baseline : Epoch → ℚ
  candidate : Epoch → ℚ
  baselineRow : Epoch → ℝ
  candidateRow : Epoch → ℝ
  marker : Fin 4 → Epoch

/-- Numerical readings and quantity correspondence. The baseline boxes retain
all 65 supplied rows. A missing lower endpoint means upper clipping relative
to the SAME assigned top, not permission to insert an unobserved low error.
`baseline_ordinate` and `candidate_ordinate` are the explicit unsmoothed,
shared-series interpretation at every eligible completed epoch. -/
structure Admitted (d : Display) : Prop where
  axes : d.calibration.Admitted
  marker_x : ∀ j, (Data.markerXLower j : ℝ) ≤ d.calibration.x (d.marker j) ∧
    d.calibration.x (d.marker j) ≤ (Data.markerXUpper j : ℝ)
  baseline_boxes : ∀ i : Fin 65,
    d.baselineRow (prefixIndex i) ≤ (Data.baselineUpper i : ℝ) ∧
    (match Data.baselineLower i with
      | none => d.baselineRow (prefixIndex i) ≤ d.calibration.top
      | some lo => (lo : ℝ) ≤ d.baselineRow (prefixIndex i))
  first_candidate_box :
    (Data.targetRowLower : ℝ) ≤ d.candidateRow (d.marker 0) ∧
    d.candidateRow (d.marker 0) ≤ (Data.targetRowUpper : ℝ)
  second_candidate_box :
    (Data.secondRowLower : ℝ) ≤ d.candidateRow (d.marker 1) ∧
    d.candidateRow (d.marker 1) ≤ (Data.secondRowUpper : ℝ)
  baseline_ordinate : ∀ i, (d.baseline i : ℝ) = d.calibration.error (d.baselineRow i)
  candidate_ordinate : ∀ i, (d.candidate i : ℝ) = d.calibration.error (d.candidateRow i)

/-- The target is the assigned first black-square error, not a new threshold. -/
def target (d : Display) : ℚ := d.candidate (d.marker 0)

theorem marker_epochs (d : Display) (h : Admitted d) (j : Fin 4) :
    completedEpoch (d.marker j) = Data.markerEpoch j :=
  marker_integer_identification d.calibration h.axes j (d.marker j) (h.marker_x j)

theorem first_marker_index (d : Display) (h : Admitted d) : d.marker 0 = 9 := by
  have hm := marker_epochs d h 0
  norm_num [Data.markerEpoch, completedEpoch] at hm
  apply Fin.ext
  change (d.marker 0).val = 9
  omega

theorem second_marker_index (d : Display) (h : Admitted d) : d.marker 1 = 29 := by
  have hm := marker_epochs d h 1
  norm_num [Data.markerEpoch, completedEpoch] at hm
  apply Fin.ext
  change (d.marker 1).val = 29
  omega

theorem target_at_epoch10 (d : Display) (h : Admitted d) :
    d.candidate 9 = target d := by
  simp only [target, first_marker_index d h]

/-- The supplied upper endpoints, not desired error orders, bound each prefix. -/
theorem baseline_prefix_upper (d : Display) (h : Admitted d)
    (n : ℕ) (hn : n ≤ 65) (upper : ℚ)
    (hu : ∀ i : Fin 65, i.val + 1 ≤ n → Data.baselineUpper i ≤ upper)
    (i : Epoch) (hi : completedEpoch i ≤ n) : d.baselineRow i ≤ (upper : ℝ) := by
  have hiv : i.val < 65 := by
    dsimp [completedEpoch] at hi
    omega
  let j : Fin 65 := ⟨i.val, hiv⟩
  have hj : prefixIndex j = i := by apply Fin.ext; rfl
  have hr := (h.baseline_boxes j).1
  rw [hj] at hr
  have hupper := hu j (by simpa [j, completedEpoch] using hi)
  have hupperReal : (Data.baselineUpper j : ℝ) ≤ (upper : ℝ) := by
    exact_mod_cast hupper
  exact hr.trans hupperReal

theorem baseline_candidate_gap (d : Display) (h : Admitted d)
    (i j : Epoch) (gap : ℚ) (hg : 0 ≤ gap)
    (hr : d.baselineRow i + (gap : ℝ) ≤ d.candidateRow j) :
    20 * gap / 597 ≤ d.baseline i - d.candidate j := by
  have hgReal : (0 : ℝ) ≤ gap := by exact_mod_cast hg
  have hh := d.calibration.error_gap h.axes (d.baselineRow i)
    (d.candidateRow j) gap hgReal hr
  rw [← h.baseline_ordinate i, ← h.candidate_ordinate j] at hh
  exact_mod_cast hh

/-- Every baseline observation before epoch 62 exceeds the same target by a
positive amount. No condition on a desired first crossing is assumed. -/
theorem baseline_prefix_exclusion (d : Display) (h : Admitted d)
    (i : Epoch) (hi : completedEpoch i ≤ 61) :
    20 / 597 ≤ d.baseline i - target d := by
  have hb := baseline_prefix_upper d h 61 (by omega) 392 Data.prefix_upper_61 i hi
  have hc := h.first_candidate_box.1
  norm_num [Data.targetRowLower] at hc
  have hg := baseline_candidate_gap d h i (d.marker 0) 1 (by norm_num)
    (by norm_num at hb ⊢; linarith)
  simpa [target] using hg

theorem baseline_epoch65_attains (d : Display) (h : Admitted d) :
    d.baseline 64 ≤ target d := by
  have hb := (h.baseline_boxes (64 : Fin 65)).2
  change (400 : ℝ) ≤ d.baselineRow 64 at hb
  have hc := h.first_candidate_box.2
  norm_num [Data.targetRowUpper] at hc
  have he := d.calibration.error_antitone h.axes (show
    d.candidateRow (d.marker 0) ≤ d.baselineRow 64 by linarith)
  rw [← h.baseline_ordinate 64, ← h.candidate_ordinate (d.marker 0)] at he
  exact_mod_cast he

/-- Equality attains the target. `none` is inherited from the existing query. -/
def firstAttainment (values : Epoch → ℚ) (q : ℚ) : Option Epoch :=
  firstAtMost Finset.univ values q

def firstBudget (values : Epoch → ℚ) (q : ℚ) : Option ℚ :=
  (firstAttainment values q).map budget

theorem firstAttainment_none_iff (values : Epoch → ℚ) (q : ℚ) :
    firstAttainment values q = none ↔ ∀ i, q < values i := by
  simp [firstAttainment, firstAtMost_eq_none_iff]

theorem firstAttainment_some_iff (values : Epoch → ℚ) (q : ℚ) (i : Epoch) :
    firstAttainment values q = some i ↔
      values i ≤ q ∧ ∀ j, values j ≤ q → i ≤ j := by
  simp [firstAttainment, firstAtMost_eq_some_iff]

private theorem first_exists_le (values : Epoch → ℚ) (q : ℚ)
    (j : Epoch) (hj : values j ≤ q) :
    ∃ i, firstAttainment values q = some i ∧ i ≤ j := by
  cases he : firstAttainment values q with
  | none =>
      have hn := (firstAttainment_none_iff values q).mp he j
      exact False.elim (not_lt_of_ge hj hn)
  | some i =>
      exact ⟨i, rfl, ((firstAttainment_some_iff values q i).mp he).2 j hj⟩

/-- Later epochs are fully retained; arbitrary values at epochs 66 through 150
cannot move a first attainment already forced into this interval. The candidate
first attainment is only bounded above by its designated epoch-10 observation. -/
theorem first_attainment_bounds (d : Display) (h : Admitted d) :
    ∃ bi ci : Epoch,
      firstAttainment d.baseline (target d) = some bi ∧
      firstAttainment d.candidate (target d) = some ci ∧
      62 ≤ budget bi ∧ budget bi ≤ 65 ∧
      1 ≤ budget ci ∧ budget ci ≤ 10 := by
  obtain ⟨bi, hb, hbi⟩ := first_exists_le d.baseline (target d) 64
    (baseline_epoch65_attains d h)
  obtain ⟨ci, hc, hci⟩ := first_exists_le d.candidate (target d) 9
    (le_of_eq (target_at_epoch10 d h))
  have hblo : 62 ≤ budget bi := by
    by_contra hnot
    have hlt : budget bi < 62 := lt_of_not_ge hnot
    change (completedEpoch bi : ℚ) < 62 at hlt
    have hnat : completedEpoch bi < 62 := by exact_mod_cast hlt
    have hex := baseline_prefix_exclusion d h bi (by omega)
    have hatt := ((firstAttainment_some_iff _ _ _).mp hb).1
    norm_num at hex
    linarith
  have hbhi : budget bi ≤ 65 := by
    have hh := budget_mono hbi
    simpa [budget, completedEpoch] using hh
  have hclo : 1 ≤ budget ci := by
    change (1 : ℚ) ≤ (completedEpoch ci : ℚ)
    exact_mod_cast (completedEpoch_bounds ci).1
  have hchi : budget ci ≤ 10 := by
    have hh := budget_mono hci
    simpa [budget, completedEpoch] using hh
  exact ⟨bi, ci, hb, hc, hblo, hbhi, hclo, hchi⟩

/-- The upper ratio bound is for the designated marker budget, not for the
candidate's possibly earlier first attainment. Both denominators are positive. -/
theorem first_attainment_budget_comparison (d : Display) (h : Admitted d) :
    ∃ b c : ℚ,
      firstBudget d.baseline (target d) = some b ∧
      firstBudget d.candidate (target d) = some c ∧
      62 ≤ b ∧ b ≤ 65 ∧ 1 ≤ c ∧ c ≤ 10 ∧
      0 < b ∧ 0 < c ∧
      31 / 5 ≤ b / 10 ∧ b / 10 ≤ 13 / 2 ∧ 31 / 5 ≤ b / c := by
  obtain ⟨bi, ci, hb, hc, hbl, hbu, hcl, hcu⟩ := first_attainment_bounds d h
  have hbp := budget_pos bi
  have hcp := budget_pos ci
  refine ⟨budget bi, budget ci, ?_, ?_, hbl, hbu, hcl, hcu, hbp, hcp, ?_, ?_, ?_⟩
  · simp [firstBudget, hb]
  · simp [firstBudget, hc]
  · linarith
  · linarith
  · apply (le_div_iff₀ hcp).mpr
    linarith

/-- Real deadlines select complete integer-epoch observations. -/
noncomputable def availableEpochs (deadline : ℝ) : Finset Epoch := by
  classical
  exact Finset.univ.filter fun i => (completedEpoch i : ℝ) ≤ deadline

noncomputable def availableError (values : Epoch → ℚ) (deadline : ℝ) : Option ℚ :=
  minimumValue (availableEpochs deadline) values

theorem mem_availableEpochs (deadline : ℝ) (i : Epoch) :
    i ∈ availableEpochs deadline ↔ (completedEpoch i : ℝ) ≤ deadline := by
  classical
  simp [availableEpochs]

theorem availableError_none_iff (values : Epoch → ℚ) (deadline : ℝ) :
    availableError values deadline = none ↔ deadline < 1 := by
  classical
  rw [availableError, minimumValue_eq_none_iff]
  constructor
  · intro he
    by_contra hn
    have hm : (0 : Epoch) ∈ availableEpochs deadline :=
      (mem_availableEpochs _ _).mpr (by simpa [completedEpoch] using le_of_not_gt hn)
    rw [he] at hm
    exact Finset.notMem_empty _ hm
  · intro hd
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    have hh := (mem_availableEpochs _ _).mp hi
    have hl : (1 : ℝ) ≤ completedEpoch i := by
      exact_mod_cast (completedEpoch_bounds i).1
    linarith

/-- A candidate observation bounds its available minimum; a complete baseline
prefix bounds the baseline minimum. The minimizing index need not be the latest. -/
theorem available_gap (d : Display) (h : Admitted d) (deadline : ℝ)
    (j : Epoch) (hj : (completedEpoch j : ℝ) ≤ deadline)
    (gap : ℚ) (hg : 0 ≤ gap)
    (hrows : ∀ i, (completedEpoch i : ℝ) ≤ deadline →
      d.baselineRow i + (gap : ℝ) ≤ d.candidateRow j) :
    ∃ b c : ℚ,
      availableError d.baseline deadline = some b ∧
      availableError d.candidate deadline = some c ∧
      c ≤ d.candidate j ∧ c - b ≤ -(20 * gap / 597) := by
  classical
  have hm : j ∈ availableEpochs deadline := (mem_availableEpochs _ _).mpr hj
  have hn : (availableEpochs deadline).Nonempty := ⟨j, hm⟩
  let b := minimum (availableEpochs deadline) d.baseline hn
  let c := minimum (availableEpochs deadline) d.candidate hn
  have hc : c ≤ d.candidate j := minimum_le _ _ hn hm
  obtain ⟨i, hi, he⟩ := minimum_attained (availableEpochs deadline) d.baseline hn
  have hgap := baseline_candidate_gap d h i j gap hg
    (hrows i ((mem_availableEpochs _ _).mp hi))
  change d.baseline i = b at he
  refine ⟨b, c, ?_, ?_, hc, ?_⟩
  · simp [availableError, minimumValue, hn, b]
  · simp [availableError, minimumValue, hn, c]
  · linarith

/-- Every real deadline in [10,62) is covered, including noninteger deadlines. -/
theorem all_deadlines_before62 (d : Display) (h : Admitted d)
    (deadline : ℝ) (hl : 10 ≤ deadline) (hu : deadline < 62) :
    ∃ b c : ℚ,
      availableError d.baseline deadline = some b ∧
      availableError d.candidate deadline = some c ∧
      c ≤ target d ∧ c - b ≤ -(20 / 597) ∧ c < b := by
  have hj : (completedEpoch (9 : Epoch) : ℝ) ≤ deadline := by
    simpa [completedEpoch] using hl
  have hrows : ∀ i, (completedEpoch i : ℝ) ≤ deadline →
      d.baselineRow i + (1 : ℝ) ≤ d.candidateRow 9 := by
    intro i hi
    have hreal : (completedEpoch i : ℝ) < 62 := hi.trans_lt hu
    have hnat : completedEpoch i < 62 := by exact_mod_cast hreal
    have hb := baseline_prefix_upper d h 61 (by omega) 392 Data.prefix_upper_61 i
      (by omega)
    have hc := h.first_candidate_box.1
    rw [first_marker_index d h] at hc
    norm_num [Data.targetRowLower] at hc
    norm_num at hb
    linarith
  obtain ⟨b, c, hb, hc, hct, hgap⟩ := available_gap d h deadline 9 hj 1
    (by norm_num) (by simpa using hrows)
  refine ⟨b, c, hb, hc, ?_, ?_, ?_⟩
  · simpa [target_at_epoch10 d h] using hct
  · simpa using hgap
  · norm_num at hgap
    linarith

private theorem available_gap_at_epoch (d : Display) (h : Admitted d)
    (n : ℕ) (hn : n ≤ 65) (j : Epoch) (hj : completedEpoch j ≤ n)
    (upper lower : ℚ) (hul : upper ≤ lower)
    (hupper : ∀ i : Fin 65, i.val + 1 ≤ n → Data.baselineUpper i ≤ upper)
    (hlower : (lower : ℝ) ≤ d.candidateRow j) :
    ∃ b c : ℚ,
      availableError d.baseline n = some b ∧
      availableError d.candidate n = some c ∧
      c - b ≤ -(20 * (lower - upper) / 597) := by
  have hjReal : (completedEpoch j : ℝ) ≤ n := by exact_mod_cast hj
  obtain ⟨b, c, hb, hc, hct, hgap⟩ := available_gap d h n j hjReal (lower - upper)
    (sub_nonneg.mpr hul) (by
      intro i hi
      have hiNat : completedEpoch i ≤ n := by exact_mod_cast hi
      have hr := baseline_prefix_upper d h n hn upper hupper i hiNat
      push_cast
      linarith)
  exact ⟨b, c, hb, hc, hgap⟩

def AvailableDifferenceBound (d : Display) (deadline : ℝ) (upper : ℚ) : Prop :=
  ∃ b c : ℚ,
    availableError d.baseline deadline = some b ∧
    availableError d.candidate deadline = some c ∧ c - b ≤ upper

theorem selected_deadline_bounds (d : Display) (h : Admitted d) :
    AvailableDifferenceBound d 10 (-(3500 / 597)) ∧
    AvailableDifferenceBound d 30 (-(3880 / 597)) ∧
    AvailableDifferenceBound d 61 (-(2440 / 597)) ∧
    AvailableDifferenceBound d 65 (-(720 / 199)) := by
  have hfirst := h.first_candidate_box.1
  rw [first_marker_index d h] at hfirst
  norm_num [Data.targetRowLower] at hfirst
  have hsecond := h.second_candidate_box.1
  rw [second_marker_index d h] at hsecond
  norm_num [Data.secondRowLower] at hsecond
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hh := available_gap_at_epoch d h 10 (by omega) 9 (by decide)
      218 393 (by norm_num) Data.prefix_upper_10 hfirst
    norm_num [AvailableDifferenceBound] at hh ⊢
    exact hh
  · have hh := available_gap_at_epoch d h 30 (by omega) 29 (by decide)
      320 514 (by norm_num) Data.prefix_upper_30 hsecond
    norm_num [AvailableDifferenceBound] at hh ⊢
    exact hh
  · have hh := available_gap_at_epoch d h 61 (by omega) 29 (by decide)
      392 514 (by norm_num) Data.prefix_upper_61 hsecond
    norm_num [AvailableDifferenceBound] at hh ⊢
    exact hh
  · have hh := available_gap_at_epoch d h 65 (by omega) 29 (by decide)
      406 514 (by norm_num) (fun i _ => Data.prefix_upper_65 i) hsecond
    norm_num [AvailableDifferenceBound] at hh ⊢
    exact hh

/-- Conditional association to designated released-protocol records or
same-epoch aggregates. These inputs identify the two series and require every
completed epoch, exclude epoch zero and extra eligible evaluations, and retain
exact measurement values. They do not attest execution, seeds, settings, or
aggregation. Unsmoothing and geometric identity are the separate `Admitted`
ordinate premises. The source reader must justify BOTH structures. -/
structure ReportedAssociation (d : Display)
    (baselineRecords candidateRecords : ℕ → Option ℚ)
    (baselineEligible candidateEligible : Finset ℕ) : Prop where
  baseline_eligible : baselineEligible = Finset.Icc 1 150
  candidate_eligible : candidateEligible = Finset.Icc 1 150
  baseline_values : ∀ i, baselineRecords (completedEpoch i) = some (d.baseline i)
  candidate_values : ∀ i, candidateRecords (completedEpoch i) = some (d.candidate i)

/-- The optional scheduler-event association is supplied separately. The
geometry proves the marker epoch; it does not identify a restart call. -/
theorem designated_restart_epoch (d : Display) (h : Admitted d)
    (restartCompletedEpoch : ℕ)
    (association : restartCompletedEpoch = completedEpoch (d.marker 0)) :
    restartCompletedEpoch = 10 := by
  rw [association, marker_epochs d h]
  rfl

/-- A reported endpoint retaining the designated records, their complete domain,
and the derived quantitative comparisons. No historical association is silently
inferred from a mathematical interval assignment. -/
theorem reported_imagenet_anytime (d : Display) (h : Admitted d)
    (baselineRecords candidateRecords : ℕ → Option ℚ)
    (baselineEligible candidateEligible : Finset ℕ)
    (association : ReportedAssociation d baselineRecords candidateRecords
      baselineEligible candidateEligible) :
    baselineEligible = Finset.Icc 1 150 ∧
    candidateEligible = Finset.Icc 1 150 ∧
    candidateRecords 10 = some (target d) ∧
    (∃ b c : ℚ,
      firstBudget d.baseline (target d) = some b ∧
      firstBudget d.candidate (target d) = some c ∧
      62 ≤ b ∧ b ≤ 65 ∧ 1 ≤ c ∧ c ≤ 10 ∧
      0 < b ∧ 0 < c ∧
      31 / 5 ≤ b / 10 ∧ b / 10 ≤ 13 / 2 ∧ 31 / 5 ≤ b / c) ∧
    (∀ deadline : ℝ, 10 ≤ deadline → deadline < 62 →
      ∃ b c : ℚ,
        availableError d.baseline deadline = some b ∧
        availableError d.candidate deadline = some c ∧
        c ≤ target d ∧ c - b ≤ -(20 / 597) ∧ c < b) ∧
    (AvailableDifferenceBound d 10 (-(3500 / 597)) ∧
      AvailableDifferenceBound d 30 (-(3880 / 597)) ∧
      AvailableDifferenceBound d 61 (-(2440 / 597)) ∧
      AvailableDifferenceBound d 65 (-(720 / 199))) := by
  refine ⟨association.baseline_eligible, association.candidate_eligible, ?_,
    first_attainment_budget_comparison d h, all_deadlines_before62 d h,
    selected_deadline_bounds d h⟩
  have hh := association.candidate_values 9
  simpa [completedEpoch, target_at_epoch10 d h] using hh

end AdamW.ReportedImageNetAnytime
