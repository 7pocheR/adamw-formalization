import AdamW.ExecutionReported
import AdamW.TerminalReports

/-!
Conditional deductions from the original paper's displayed training curves.
The figures, methods, sample domains and interval-reading assumptions are
specified in `docs/reported-training-loss-endpoints.md`. These are displayed
ordinates, not authenticated runs or final-model training risks. Differences
are candidate minus baseline. No definition of "often" or "small" is imposed.
-/

namespace AdamW.ReportedTrainingLossEndpoints

open Execution ExperimentComparisons TerminalReports

def figure3LossSource : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "Adam_AdamWR0_2.pdf",
   "2a0c5e037618e280ce55b515b50ddf35b8c2426bfe6307a1776844c43a4d5745",
   "Figure 3 top left; CIFAR-10; right boundary, nominal epoch 1800"⟩

def figure3ErrorSource : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "Adam_AdamWR0_4.pdf",
   "28a9e2dc819b4b31b876f5cda07868d690b4a106235030bb8d98e3cfb50842eb",
   "Figure 3 top right; CIFAR-10 Top-1 percent; nominal epoch 1800"⟩

def supplement4Source : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "ImageNetAdam_AdamWR0_2.pdf",
   "e4a8fa53fafec6fdd53ba1d4505a280ab9f63690d06f5d48e9197f2a41136e0f",
   "Supplement Figure 4 top left; ImageNet32x32; right boundary near epoch 64"⟩

def supplement5Source : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "cifar10_training.pdf",
   "ea556a3ec42145818604da9f3edc3c7b1d3b460b531ca0579ee59ae676929f3d",
   "Supplement Figure 5 bottom; CIFAR-10; cross-entropy versus epochs"⟩

def supplement6Source : PaperLocation :=
  ⟨"arXiv:1711.05101v3", "imagenet_training.pdf",
   "a7e7307ac8e753ba306db79c4c4feedd265249a579db728707cebd02d963e749",
   "Supplement Figure 6 bottom; ImageNet32x32; cross-entropy versus epochs"⟩

/-! Figure 3: all 84 cross-method pairs at the terminal displayed abscissa.
Each panel has its own enumeration; no loss/error setting association follows.
The indices in each panel enumerate curves in decreasing terminal ordinate.
Only the bounds used below are supplied, not invented exact ordinates. -/

structure Figure3Terminal where
  adamLoss : Fin 12 → ℚ
  adamwLoss : Fin 7 → ℚ
  adamError : Fin 12 → ℚ
  adamwError : Fin 7 → ℚ
  loss_nonneg : (∀ a, 0 ≤ adamLoss a) ∧ (∀ w, 0 ≤ adamwLoss w)
  adamLoss_upper : ∀ a, adamLoss a ≤ 1 / 10
  adamwLoss_upper : ∀ w, adamwLoss w ≤ 3 / 1000
  adamLoss_first_four : ∀ a, a.val < 4 → 4 / 1000 ≤ adamLoss a
  adamLoss_last : adamLoss 11 ≤ 3 / 10000
  adamwLoss_first : 2 / 1000 ≤ adamwLoss 0
  adamError_bounds : ∀ a, 352 / 100 ≤ adamError a ∧ adamError a ≤ 52 / 10
  adamwError_bounds : ∀ w, 3 ≤ adamwError w ∧ adamwError w ≤ 36 / 10
  adamwError_last_six : ∀ w, 0 < w.val → adamwError w ≤ 351 / 100

def figure3LossCounts (a : Figure3Terminal) : SignCounts :=
  signCounts (Finset.univ : Finset (Fin 12 × Fin 7))
    (fun p => a.adamwLoss p.2 - a.adamLoss p.1)

def figure3ErrorCounts (a : Figure3Terminal) : SignCounts :=
  signCounts (Finset.univ : Finset (Fin 12 × Fin 7))
    (fun p => a.adamwError p.2 - a.adamError p.1)

theorem figure3_error_negative_count (a : Figure3Terminal) :
    72 ≤ (figure3ErrorCounts a).negative := by
  let good : Finset (Fin 12 × Fin 7) := Finset.univ.filter (fun p => 0 < p.2.val)
  have size : good.card = 72 := by decide +kernel
  have sub : good ⊆ Finset.univ.filter
      (fun p : Fin 12 × Fin 7 => a.adamwError p.2 - a.adamError p.1 < 0) := by
    intro p hp
    have hw := a.adamwError_last_six p.2 (Finset.mem_filter.mp hp).2
    have ha := (a.adamError_bounds p.1).1
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have h := Finset.card_le_card sub
  change 72 ≤ (Finset.univ.filter
    (fun p : Fin 12 × Fin 7 => a.adamwError p.2 - a.adamError p.1 < 0)).card
  simpa only [size] using h

theorem figure3_loss_negative_count (a : Figure3Terminal) :
    28 ≤ (figure3LossCounts a).negative := by
  let good : Finset (Fin 12 × Fin 7) := Finset.univ.filter (fun p => p.1.val < 4)
  have size : good.card = 28 := by decide +kernel
  have sub : good ⊆ Finset.univ.filter
      (fun p : Fin 12 × Fin 7 => a.adamwLoss p.2 - a.adamLoss p.1 < 0) := by
    intro p hp
    have ha := a.adamLoss_first_four p.1 (Finset.mem_filter.mp hp).2
    have hw := a.adamwLoss_upper p.2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩
  have h := Finset.card_le_card sub
  change 28 ≤ (Finset.univ.filter
    (fun p : Fin 12 × Fin 7 => a.adamwLoss p.2 - a.adamLoss p.1 < 0)).card
  simpa only [size] using h

theorem figure3_loss_positive_count (a : Figure3Terminal) :
    0 < (figure3LossCounts a).positive := by
  apply (signCounts_positive_pos_iff _ _).mpr
  exact ⟨(11, 0), Finset.mem_univ _, by
    have h := a.adamLoss_last
    have h' := a.adamwLoss_first
    linarith⟩

theorem figure3_counts_total (a : Figure3Terminal) :
    (figure3LossCounts a).negative + (figure3LossCounts a).zero +
        (figure3LossCounts a).positive = 84 ∧
      (figure3ErrorCounts a).negative + (figure3ErrorCounts a).zero +
        (figure3ErrorCounts a).positive = 84 := by
  constructor
  · simpa [figure3LossCounts] using
      (signCounts_total (Finset.univ : Finset (Fin 12 × Fin 7))
        (fun p => a.adamwLoss p.2 - a.adamLoss p.1))
  · simpa [figure3ErrorCounts] using
      (signCounts_total (Finset.univ : Finset (Fin 12 × Fin 7))
        (fun p => a.adamwError p.2 - a.adamError p.1))

theorem figure3_terminal_report (a : Figure3Terminal) :
    28 ≤ (figure3LossCounts a).negative ∧ (figure3LossCounts a).negative ≤ 83 ∧
      72 ≤ (figure3ErrorCounts a).negative ∧
      (figure3ErrorCounts a).zero + (figure3ErrorCounts a).positive ≤ 12 := by
  have total := figure3_counts_total a
  have pos := figure3_loss_positive_count a
  have loss := figure3_loss_negative_count a
  have err := figure3_error_negative_count a
  omega

/-! Supplement Figure 4: lower envelopes of complete displayed setting sets.
The setting counts are deliberately parameters; the CIFAR counts are not reused.
The witness indices certify attainment of upper bounds, not which setting wins. -/

structure Supplement4Terminal (nA nW : ℕ) where
  adam : Fin nA → ℚ
  adamw : Fin nW → ℚ
  adamWitness : Fin nA
  adamwWitness : Fin nW
  adam_lower : ∀ i, 95 / 100 ≤ adam i
  adamw_lower : ∀ i, 85 / 100 ≤ adamw i
  adam_witness_upper : adam adamWitness ≤ 102 / 100
  adamw_witness_upper : adamw adamwWitness ≤ 94 / 100

def Supplement4Terminal.adamMinimum {nA nW : ℕ} (a : Supplement4Terminal nA nW) : ℚ :=
  minimum Finset.univ a.adam ⟨a.adamWitness, Finset.mem_univ _⟩

def Supplement4Terminal.adamwMinimum {nA nW : ℕ} (a : Supplement4Terminal nA nW) : ℚ :=
  minimum Finset.univ a.adamw ⟨a.adamwWitness, Finset.mem_univ _⟩

theorem supplement4_loss_difference {nA nW : ℕ} (a : Supplement4Terminal nA nW) :
    -17 / 100 ≤ a.adamwMinimum - a.adamMinimum ∧
      a.adamwMinimum - a.adamMinimum ≤ -1 / 100 := by
  obtain ⟨ia, _, ha⟩ := minimum_attained Finset.univ a.adam
    ⟨a.adamWitness, Finset.mem_univ _⟩
  obtain ⟨iw, _, hw⟩ := minimum_attained Finset.univ a.adamw
    ⟨a.adamwWitness, Finset.mem_univ _⟩
  have al := a.adam_lower ia
  have wl := a.adamw_lower iw
  have au := (minimum_le Finset.univ a.adam
    ⟨a.adamWitness, Finset.mem_univ _⟩ (Finset.mem_univ a.adamWitness)).trans
    a.adam_witness_upper
  have wu := (minimum_le Finset.univ a.adamw
    ⟨a.adamwWitness, Finset.mem_univ _⟩ (Finset.mem_univ a.adamwWitness)).trans
    a.adamw_witness_upper
  change -17 / 100 ≤ _ - _ ∧ _ - _ ≤ -1 / 100
  dsimp [Supplement4Terminal.adamMinimum, Supplement4Terminal.adamwMinimum]
  constructor <;> linarith

/-! Supplement Figures 5/6: every target of the declared finite samples.
Bounds are in cross-entropy units; integer entries below are divided by 10^6.
The common abscissa interpretation is required separately from ordinate bounds. -/

structure Panel (k : ℕ) where
  source : PaperLocation
  dataset : String
  baselineMethod : String
  candidateMethod : String
  nominalEpoch : Fin k → ℚ
  epochRadius : ℚ
  baselineLower : Fin k → ℚ
  baselineUpper : Fin k → ℚ
  candidateLower : Fin k → ℚ
  candidateUpper : Fin k → ℚ
  baseline_ordered : ∀ i, baselineLower i ≤ baselineUpper i
  candidate_ordered : ∀ i, candidateLower i ≤ candidateUpper i

def Panel.baselineReading {k : ℕ} (p : Panel k) (i : Fin k) : Reading :=
  .figure (p.baselineLower i) (p.baselineUpper i) (p.baseline_ordered i)
    "Displayed cross-entropy; conservative pixel and calibration enclosure."

def Panel.candidateReading {k : ℕ} (p : Panel k) (i : Fin k) : Reading :=
  .figure (p.candidateLower i) (p.candidateUpper i) (p.candidate_ordered i)
    "Displayed cross-entropy; conservative pixel and calibration enclosure."

structure Values {k : ℕ} (p : Panel k) where
  baseline : Fin k → ℚ
  candidate : Fin k → ℚ
  baseline_admitted : ∀ i, (p.baselineReading i).Admits (baseline i)
  candidate_admitted : ∀ i, (p.candidateReading i).Admits (candidate i)

def counts {k : ℕ} {p : Panel k} (v : Values p) : SignCounts :=
  signCounts Finset.univ (fun i => v.candidate i - v.baseline i)

def earlier {k : ℕ} {p : Panel k} (v : Values p) : Prop :=
  EarlierAtEveryTarget Finset.univ v.baseline v.candidate

def guaranteedNegative {k : ℕ} (p : Panel k) : ℕ :=
  (Finset.univ.filter (fun i => p.candidateUpper i < p.baselineLower i)).card

theorem negative_count_bound {k : ℕ} {p : Panel k} (v : Values p) :
    guaranteedNegative p ≤ (counts v).negative := by
  change (Finset.univ.filter (fun i : Fin k => p.candidateUpper i < p.baselineLower i)).card ≤
    (Finset.univ.filter (fun i : Fin k => v.candidate i - v.baseline i < 0)).card
  apply Finset.card_le_card
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  have hc : v.candidate i ≤ p.candidateUpper i := (v.candidate_admitted i).2
  have hb : p.baselineLower i ≤ v.baseline i := (v.baseline_admitted i).1
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩

theorem count_total {k : ℕ} {p : Panel k} (v : Values p) :
    (counts v).negative + (counts v).zero + (counts v).positive = k := by
  simpa [counts] using (signCounts_total (Finset.univ : Finset (Fin k))
    (fun i => v.candidate i - v.baseline i))

/-- A finite comparison can have exactly one undecided baseline sample.
Other samples may be matched at an earlier index, including a pre-restart point. -/
theorem earlier_iff_at_critical {k : ℕ} {p : Panel k} (v : Values p) (c : Fin k)
    (safe : ∀ j, j ≠ c → ∃ i, i ≤ j ∧ p.candidateUpper i ≤ p.baselineLower j)
    (prior : ∀ i, i < c → p.baselineUpper c < p.candidateLower i) :
    earlier v ↔ v.candidate c ≤ v.baseline c := by
  rw [earlier, earlierAtEveryTarget_iff]
  constructor
  · intro h
    obtain ⟨i, _, before, below⟩ := h c (Finset.mem_univ _)
    by_cases same : i = c
    · simpa [same] using below
    · have hlt : i < c := lt_of_le_of_ne before same
      have hp := prior i hlt
      have hc : p.candidateLower i ≤ v.candidate i := (v.candidate_admitted i).1
      have hb : v.baseline c ≤ p.baselineUpper c := (v.baseline_admitted c).2
      linarith
  · intro hc j _
    by_cases same : j = c
    · subst j
      exact ⟨c, Finset.mem_univ _, le_rfl, hc⟩
    · obtain ⟨i, before, below⟩ := safe j same
      exact ⟨i, Finset.mem_univ _, before,
        (v.candidate_admitted i).2.trans (below.trans (v.baseline_admitted j).1)⟩

def cifarOrdinary : Panel 9 where
  source := supplement5Source
  dataset := "CIFAR-10"
  baselineMethod := "SGDW"
  candidateMethod := "AdamW"
  nominalEpoch := ![200, 400, 600, 800, 1000, 1200, 1400, 1600, 1800]
  epochRadius := 10
  baselineLower := fun i => (![78000, 64000, 53000, 42000, 29000, 16000, 5200, 400, 250] i : ℚ) / 1000000
  baselineUpper := fun i => (![96000, 78000, 66000, 52000, 36000, 22000, 6600, 550, 330] i : ℚ) / 1000000
  candidateLower := fun i => (![50000, 40000, 33000, 25000, 17000, 9000, 3500, 480, 40] i : ℚ) / 1000000
  candidateUpper := fun i => (![62000, 50000, 40000, 31000, 22000, 12000, 4700, 720, 90] i : ℚ) / 1000000
  baseline_ordered := by decide +kernel
  candidate_ordered := by decide +kernel

def cifarRestart : Panel 9 where
  source := supplement5Source
  dataset := "CIFAR-10"
  baselineMethod := "SGDWR"
  candidateMethod := "AdamWR"
  nominalEpoch := ![200, 400, 600, 690, 800, 1000, 1200, 1400, 1490]
  epochRadius := 10
  baselineLower := fun i => (![100000, 120000, 11000, 850, 105000, 70000, 30000, 800, 460] i : ℚ) / 1000000
  baselineUpper := fun i => (![145000, 150000, 23000, 1100, 125000, 86000, 41000, 1700, 570] i : ℚ) / 1000000
  candidateLower := fun i => (![50000, 78000, 8000, 430, 67000, 45000, 19000, 1300, 310] i : ℚ) / 1000000
  candidateUpper := fun i => (![85000, 95000, 14500, 750, 84000, 59000, 27000, 2500, 420] i : ℚ) / 1000000
  baseline_ordered := by decide +kernel
  candidate_ordered := by decide +kernel

def imageNetOrdinary : Panel 3 where
  source := supplement6Source
  dataset := "ImageNet32x32"
  baselineMethod := "SGDW"
  candidateMethod := "AdamW"
  nominalEpoch := ![50, 100, 150]
  epochRadius := 1
  baselineLower := fun i => (![2010000, 1530000, 790000] i : ℚ) / 1000000
  baselineUpper := fun i => (![2100000, 1620000, 840000] i : ℚ) / 1000000
  candidateLower := fun i => (![1950000, 1430000, 0] i : ℚ) / 1000000
  candidateUpper := fun i => (![2040000, 1520000, 785000] i : ℚ) / 1000000
  baseline_ordered := by decide +kernel
  candidate_ordered := by decide +kernel

def imageNetRestart : Panel 3 where
  source := supplement6Source
  dataset := "ImageNet32x32"
  baselineMethod := "SGDWR"
  candidateMethod := "AdamWR"
  nominalEpoch := ![50, 100, 150]
  epochRadius := 1
  baselineLower := fun i => (![2110000, 2070000, 965000] i : ℚ) / 1000000
  baselineUpper := fun i => (![2240000, 2170000, 1020000] i : ℚ) / 1000000
  candidateLower := fun i => (![2040000, 2020000, 880000] i : ℚ) / 1000000
  candidateUpper := fun i => (![2170000, 2120000, 960000] i : ℚ) / 1000000
  baseline_ordered := by decide +kernel
  candidate_ordered := by decide +kernel

theorem cifar_ordinary_count (v : Values cifarOrdinary) : 8 ≤ (counts v).negative := by
  have h := negative_count_bound v
  have n : guaranteedNegative cifarOrdinary = 8 := by decide +kernel
  simpa only [n] using h

theorem cifar_restart_count (v : Values cifarRestart) : 7 ≤ (counts v).negative := by
  have h := negative_count_bound v
  have n : guaranteedNegative cifarRestart = 7 := by decide +kernel
  simpa only [n] using h

theorem imageNet_ordinary_count (v : Values imageNetOrdinary) : 2 ≤ (counts v).negative := by
  have h := negative_count_bound v
  have n : guaranteedNegative imageNetOrdinary = 2 := by decide +kernel
  simpa only [n] using h

theorem imageNet_restart_count (v : Values imageNetRestart) : 1 ≤ (counts v).negative := by
  have h := negative_count_bound v
  have n : guaranteedNegative imageNetRestart = 1 := by decide +kernel
  simpa only [n] using h

theorem cifar_ordinary_all_targets_iff (v : Values cifarOrdinary) :
    earlier v ↔ v.candidate 7 ≤ v.baseline 7 :=
  earlier_iff_at_critical v 7 (by decide +kernel) (by decide +kernel)

theorem cifar_restart_all_targets_iff (v : Values cifarRestart) :
    earlier v ↔ v.candidate 2 ≤ v.baseline 2 :=
  earlier_iff_at_critical v 2 (by decide +kernel) (by decide +kernel)

theorem imageNet_ordinary_all_targets_iff (v : Values imageNetOrdinary) :
    earlier v ↔ v.candidate 0 ≤ v.baseline 0 :=
  earlier_iff_at_critical v 0 (by decide +kernel) (by decide +kernel)

end AdamW.ReportedTrainingLossEndpoints
