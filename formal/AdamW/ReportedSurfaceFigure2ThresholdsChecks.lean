import AdamW.ReportedSurfaceFigure2Thresholds

/-! Focused consequences of the four exact Figure 2 threshold identities. -/

namespace AdamW.ReportedSurfaceFigure2ThresholdsChecks

open AdamW.ReportedSurface AdamW.ReportedSurfaceFigure2Thresholds
open AdamW.Execution.Paper.Surfaces

private theorem rates_nonempty : (Finset.univ : Finset (Fin 11)).Nonempty :=
  ⟨0, Finset.mem_univ _⟩

private theorem rat_pair_fst {a b : ℚ} (p : ℚ × ℚ)
    (h : (a, b) = p) : a = p.1 := by
  cases h
  rfl

private theorem rat_pair_snd {a b : ℚ} (p : ℚ × ℚ)
    (h : (a, b) = p) : b = p.2 := by
  cases h
  rfl

/-- The SGDW index-4 interval yields both membership tests at every tolerance,
including their boundary values. -/
theorem sgdw_index4_every_tolerance (ε : ℚ) :
    ((4 : Fin 11) ∈ possibleCommon F2Sgdw.readings Finset.univ ε ↔
      (1/16 : ℚ) ≤ ε) ∧
    ((4 : Fin 11) ∈ robustCommon F2Sgdw.readings Finset.univ ε ↔
      (7/16 : ℚ) ≤ ε) := by
  have hv : sgdwProfile 4 = ((1/16 : ℚ), (7/16 : ℚ)) := by decide +kernel
  have hp : maxPossibleThreshold F2Sgdw.readings Finset.univ rates_nonempty 4 =
      (sgdwProfile 4).1 := rat_pair_fst (sgdwProfile 4) (sgdw_profile_exact 4)
  have hr : maxRobustThreshold F2Sgdw.readings Finset.univ rates_nonempty 4 =
      (sgdwProfile 4).2 := rat_pair_snd (sgdwProfile 4) (sgdw_profile_exact 4)
  rw [hv] at hp hr
  constructor
  · calc
      (4 : Fin 11) ∈ possibleCommon F2Sgdw.readings Finset.univ ε ↔
          maxPossibleThreshold F2Sgdw.readings Finset.univ rates_nonempty 4 ≤ ε :=
        mem_possibleCommon_iff_max F2Sgdw.readings Finset.univ rates_nonempty ε 4
      _ ↔ (1/16 : ℚ) ≤ ε := by rw [hp]
  · calc
      (4 : Fin 11) ∈ robustCommon F2Sgdw.readings Finset.univ ε ↔
          maxRobustThreshold F2Sgdw.readings Finset.univ rates_nonempty 4 ≤ ε :=
        mem_robustCommon_iff_max F2Sgdw.readings Finset.univ rates_nonempty ε 4
      _ ↔ (7/16 : ℚ) ≤ ε := by rw [hr]

/-- The zero possible threshold for AdamW does not remove its 745/8 robust
threshold, whose admitted interval includes the censored cells. -/
theorem adamw_index4_every_tolerance (ε : ℚ) :
    ((4 : Fin 11) ∈ possibleCommon F2Adamw.readings Finset.univ ε ↔ 0 ≤ ε) ∧
    ((4 : Fin 11) ∈ robustCommon F2Adamw.readings Finset.univ ε ↔
      (745/8 : ℚ) ≤ ε) := by
  obtain ⟨hp, hr⟩ := adamw_index4_thresholds
  constructor
  · calc
      (4 : Fin 11) ∈ possibleCommon F2Adamw.readings Finset.univ ε ↔
          maxPossibleThreshold F2Adamw.readings Finset.univ rates_nonempty 4 ≤ ε :=
        mem_possibleCommon_iff_max F2Adamw.readings Finset.univ rates_nonempty ε 4
      _ ↔ 0 ≤ ε := by rw [hp]
  · calc
      (4 : Fin 11) ∈ robustCommon F2Adamw.readings Finset.univ ε ↔
          maxRobustThreshold F2Adamw.readings Finset.univ rates_nonempty 4 ≤ ε :=
        mem_robustCommon_iff_max F2Adamw.readings Finset.univ rates_nonempty ε 4
      _ ↔ (745/8 : ℚ) ≤ ε := by rw [hr]

/-- The reported-observation bridge yields the strict within-panel excess
comparison for designated quantities whenever both designated panels hold.
SGDW decay index 4 is 1/4000 across all eleven learning rates. This excess
comparison does not establish qualitative separability or learning-rate/decay
independence. -/
theorem reported_sgdw_vs_sgd (sgdwRuns sgdRuns : AdamW.Execution.DesignatedRuns)
    (hsgdw : ∀ a d, AdamW.Execution.ReportedHolds
      (F2Sgdw.observation a d) sgdwRuns.runs)
    (hsgd : ∀ a d, AdamW.Execution.ReportedHolds
      (F2Sgd.observation a d) sgdRuns.runs) :
    ∃ sgdwScore sgdScore : ScoreTable 11 11,
      (∀ a d, (F2Sgdw.observation a d).meaning.quantity sgdwRuns.runs =
        some (sgdwScore a d) ∧ (F2Sgdw.readings a d).Admits (sgdwScore a d)) ∧
      (∀ a d, (F2Sgd.observation a d).meaning.quantity sgdRuns.runs =
        some (sgdScore a d) ∧ (F2Sgd.readings a d).Admits (sgdScore a d)) ∧
      (∀ d, maxExcess sgdwScore Finset.univ rates_nonempty 4 <
        maxExcess sgdScore Finset.univ rates_nonempty d) := by
  obtain ⟨sgdwScore, hw, -, -, -⟩ := sgdw_reported sgdwRuns hsgdw
  obtain ⟨sgdScore, hs, -, -, -⟩ := sgd_reported sgdRuns hsgd
  have hw' : Admitted F2Sgdw.readings sgdwScore := fun a d => (hw a d).2
  have hs' : Admitted F2Sgd.readings sgdScore := fun a d => (hs a d).2
  have hstrict := (sgdw_index4_vs_every_sgd sgdwScore sgdScore hw' hs').2.2
  exact ⟨sgdwScore, sgdScore, hw, hs, hstrict⟩

end AdamW.ReportedSurfaceFigure2ThresholdsChecks
