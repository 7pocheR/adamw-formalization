import AdamW.TerminalReports
import AdamW.ScheduleRun

/-!
The restart checkpoint of the crossing ratio, related to the existing exact-real
model of the cosine schedule with warm restarts. With declared batches per
epoch, initial period and period multiplier, the first restart call follows the
end of epoch `T0` and no earlier epoch end. Which parameters the historical runs
used, and whether a plotted result at the first restart is the checkpoint at
that epoch, are not established here; correspondence of the schedule model to
the released program is a separate obligation.
-/

namespace AdamW.TerminalReports

open ExperimentComparisons ScheduleRun

/-- In the schedule model the call right after the end of epoch `T0` restarts,
and no call right after an earlier epoch end does. -/
theorem first_restart_epoch (N T0 m : ℕ) (hN : 0 < N) (hT : 0 < T0) (hm : 0 < m) :
    restartAt N T0 m (T0 * N + 1) ∧ ∀ e, e < T0 → ¬ restartAt N T0 m (e * N + 1) := by
  refine ⟨(epoch_end_before_restart_iff N T0 m T0 hN hT hm).mpr
    ⟨1, Nat.one_pos, (boundary_one T0 m).symm⟩, ?_⟩
  intro e before restart
  obtain ⟨i, positive, rfl⟩ := (epoch_end_before_restart_iff N T0 m e hN hT hm).mp restart
  have atLeast := (boundary_strictMono T0 m hT hm).monotone (show 1 ≤ i from positive)
  rw [boundary_one] at atLeast
  omega

/-- Eligible checkpoints of an epoch plan whose budget is the given epoch. -/
def checkpointsAtEpoch {k : ℕ} (plan : CheckpointPlan .epochs k) (epoch : ℕ) :
    Finset (Fin k) :=
  plan.eligible.filter fun i => plan.budget i = (epoch : ℚ)

theorem mem_checkpointsAtEpoch_iff {k : ℕ} (plan : CheckpointPlan .epochs k) (epoch : ℕ)
    (i : Fin k) :
    i ∈ checkpointsAtEpoch plan epoch ↔ i ∈ plan.eligible ∧ plan.budget i = (epoch : ℚ) :=
  Finset.mem_filter

/-- With strictly increasing budgets, at most one checkpoint has a given epoch;
with ties in the budget, every tied checkpoint is retained. -/
theorem checkpointsAtEpoch_unique {k : ℕ} (plan : CheckpointPlan .epochs k)
    (strict : StrictMono plan.budget) (epoch : ℕ) {i j : Fin k}
    (hi : i ∈ checkpointsAtEpoch plan epoch) (hj : j ∈ checkpointsAtEpoch plan epoch) :
    i = j :=
  strict.injective
    (((mem_checkpointsAtEpoch_iff _ _ _).mp hi).2.trans
      ((mem_checkpointsAtEpoch_iff _ _ _).mp hj).2.symm)

/-- A crossing report whose declared restart checkpoint lies at the first
restart epoch `T0` of the schedule model has restart budget `T0`, and its factor
is the baseline crossing budget divided by `T0`. -/
theorem restartCrossing_at_first_restart {n classes kW kR : ℕ} {s : EvaluationSet n classes}
    {planW : CheckpointPlan .epochs kW} {planR : CheckpointPlan .epochs kR}
    (baseline : Curve s planW) (candidate : Curve s planR) (metric : ClassificationMetric)
    (T0 : ℕ) (restart : Fin kR) (atRestart : restart ∈ checkpointsAtEpoch planR T0)
    {q : RestartCrossing kW kR}
    (found : restartCrossing baseline candidate metric restart = some q) :
    q.restartBudget = (T0 : ℚ) ∧ q.factor = q.crossingBudget / (T0 : ℚ) := by
  obtain ⟨-, -, budget, -, -, -⟩ := restartCrossing_fields _ _ _ _ found
  have epoch := ((mem_checkpointsAtEpoch_iff _ _ _).mp atRestart).2
  refine ⟨budget.trans epoch, ?_⟩
  rw [RestartCrossing.factor, budget, epoch]

end AdamW.TerminalReports
