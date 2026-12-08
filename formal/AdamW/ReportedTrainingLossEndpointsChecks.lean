import AdamW.ReportedTrainingLossEndpoints

/-!
Interval-consistency and non-entailment checks. Witnesses satisfy precisely the
encoded readings. They are not historical runs, complete raster reconstructions,
or results realizable by the historical training program.
-/

namespace AdamW.ReportedTrainingLossEndpoints

open Execution TerminalReports

def lowerCandidate {k : ℕ} (p : Panel k) : Values p where
  baseline := p.baselineUpper
  candidate := p.candidateLower
  baseline_admitted := fun i => ⟨p.baseline_ordered i, le_rfl⟩
  candidate_admitted := fun i => ⟨le_rfl, p.candidate_ordered i⟩

def upperCandidate {k : ℕ} (p : Panel k) : Values p where
  baseline := p.baselineLower
  candidate := p.candidateUpper
  baseline_admitted := fun i => ⟨le_rfl, p.baseline_ordered i⟩
  candidate_admitted := fun i => ⟨p.candidate_ordered i, le_rfl⟩

theorem cifar_ordinary_undetermined :
    (∃ v : Values cifarOrdinary, earlier v) ∧
      (∃ v : Values cifarOrdinary, ¬ earlier v) := by
  constructor
  · refine ⟨lowerCandidate cifarOrdinary, ?_⟩
    rw [cifar_ordinary_all_targets_iff]
    decide +kernel
  · refine ⟨upperCandidate cifarOrdinary, ?_⟩
    rw [cifar_ordinary_all_targets_iff]
    decide +kernel

theorem cifar_restart_undetermined :
    (∃ v : Values cifarRestart, earlier v) ∧
      (∃ v : Values cifarRestart, ¬ earlier v) := by
  constructor
  · refine ⟨lowerCandidate cifarRestart, ?_⟩
    rw [cifar_restart_all_targets_iff]
    decide +kernel
  · refine ⟨upperCandidate cifarRestart, ?_⟩
    rw [cifar_restart_all_targets_iff]
    decide +kernel

theorem imageNet_ordinary_undetermined :
    (∃ v : Values imageNetOrdinary, earlier v) ∧
      (∃ v : Values imageNetOrdinary, ¬ earlier v) := by
  constructor
  · refine ⟨lowerCandidate imageNetOrdinary, ?_⟩
    rw [imageNet_ordinary_all_targets_iff]
    decide +kernel
  · refine ⟨upperCandidate imageNetOrdinary, ?_⟩
    rw [imageNet_ordinary_all_targets_iff]
    decide +kernel

theorem imageNet_restart_undetermined :
    (∃ v : Values imageNetRestart, earlier v) ∧
      (∃ v : Values imageNetRestart, ¬ earlier v) := by
  constructor
  · refine ⟨lowerCandidate imageNetRestart, ?_⟩
    change EarlierAtEveryTarget _ _ _
    rw [earlierAtEveryTarget_iff]
    decide +kernel
  · refine ⟨upperCandidate imageNetRestart, ?_⟩
    change ¬ EarlierAtEveryTarget _ _ _
    rw [earlierAtEveryTarget_iff]
    decide +kernel

/-- The adverse CIFAR sample assignment requires a strictly later sampled
index for the SGDW epoch-1600 loss, although eight signs are negative. -/
theorem cifar_ordinary_counterexample_crossings :
    firstAtMost Finset.univ (upperCandidate cifarOrdinary).baseline (400 / 1000000) = some 7 ∧
      firstAtMost Finset.univ (upperCandidate cifarOrdinary).candidate (400 / 1000000) = some 8 := by
  constructor <;> apply (firstAtMost_eq_some_iff _ _ _ _).mpr <;> decide +kernel

theorem panel_counts_consistent :
    counts (upperCandidate cifarOrdinary) = ⟨8, 0, 1⟩ ∧
      counts (lowerCandidate cifarOrdinary) = ⟨9, 0, 0⟩ ∧
      counts (upperCandidate cifarRestart) = ⟨7, 0, 2⟩ ∧
      counts (lowerCandidate cifarRestart) = ⟨9, 0, 0⟩ ∧
      counts (upperCandidate imageNetOrdinary) = ⟨2, 0, 1⟩ ∧
      counts (upperCandidate imageNetRestart) = ⟨1, 0, 2⟩ := by
  decide +kernel

/-- A consistency model of the deliberately coarse Figure 3 enclosures only. -/
def figure3Consistency : Figure3Terminal where
  adamLoss := fun a => if a.val < 4 then 4 / 1000 else 1 / 10000
  adamwLoss := fun w => if w = 0 then 2 / 1000 else 1 / 10000
  adamError := fun _ => 36 / 10
  adamwError := fun w => if w = 0 then 36 / 10 else 32 / 10
  loss_nonneg := by decide +kernel
  adamLoss_upper := by decide +kernel
  adamwLoss_upper := by decide +kernel
  adamLoss_first_four := by decide +kernel
  adamLoss_last := by decide +kernel
  adamwLoss_first := by decide +kernel
  adamError_bounds := by decide +kernel
  adamwError_bounds := by decide +kernel
  adamwError_last_six := by decide +kernel

theorem figure3_intervals_consistent : Nonempty Figure3Terminal := ⟨figure3Consistency⟩

def supplement4Consistency : Supplement4Terminal 1 1 where
  adam := fun _ => 98 / 100
  adamw := fun _ => 90 / 100
  adamWitness := 0
  adamwWitness := 0
  adam_lower := by decide +kernel
  adamw_lower := by decide +kernel
  adam_witness_upper := by decide +kernel
  adamw_witness_upper := by decide +kernel

theorem supplement4_intervals_consistent : Nonempty (Supplement4Terminal 1 1) :=
  ⟨supplement4Consistency⟩

example : ¬ (cifarOrdinary.candidateReading 7).Admits (1 / 10000) := by
  decide +kernel

example : StrictMono cifarOrdinary.nominalEpoch ∧ StrictMono cifarRestart.nominalEpoch ∧
    StrictMono imageNetOrdinary.nominalEpoch ∧ StrictMono imageNetRestart.nominalEpoch := by
  decide +kernel

#print axioms figure3_terminal_report
#print axioms supplement4_loss_difference
#print axioms cifar_ordinary_count
#print axioms cifar_restart_count
#print axioms imageNet_ordinary_count
#print axioms imageNet_restart_count
#print axioms cifar_ordinary_all_targets_iff
#print axioms cifar_restart_all_targets_iff
#print axioms imageNet_ordinary_all_targets_iff
#print axioms cifar_ordinary_undetermined
#print axioms cifar_restart_undetermined
#print axioms imageNet_ordinary_undetermined
#print axioms imageNet_restart_undetermined
#print axioms cifar_ordinary_counterexample_crossings
#print axioms panel_counts_consistent
#print axioms figure3_intervals_consistent
#print axioms supplement4_intervals_consistent

end AdamW.ReportedTrainingLossEndpoints
