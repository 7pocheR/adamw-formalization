import AdamW.EmpiricalBatches
import AdamW.EmpiricalScores

/-! Complete supplied observations with score-order checks on each original row.
The scores are the supplied matrix entering top-k; no crop reduction or neural
forward computation is substituted for those words. -/

namespace AdamW.EmpiricalScoredBatches

open EmpiricalTensor EmpiricalClassification EmpiricalBatches EmpiricalScores Scoring

variable {n classes batches : Nat}

def projectObservation (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor) :
    Option (RankedPredictions n classes) :=
  match projectPartition sizes indices with
  | none => none
  | some B =>
      if IdAgreement B expected identifiers then
        match collectFin (fun b => projectScoredPredictions (B.evaluationSet expected b)
          (targets b) (ranks b) (scores b)) with
        | none => none
        | some predictions => some (B.combinedPredictions predictions)
      else none

theorem projectObservation_sound (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks scores =
      some predictions) :
    ∃ (B : BatchPartition n batches) (localPredictions : ∀ b, RankedPredictions (B.size b) classes),
      projectPartition sizes indices = some B ∧ IdAgreement B expected identifiers ∧
      (∀ b, projectScoredPredictions (B.evaluationSet expected b)
        (targets b) (ranks b) (scores b) = some (localPredictions b)) ∧
      B.combinedPredictions localPredictions = predictions := by
  unfold projectObservation at accepted
  cases hb : projectPartition sizes indices with
  | none => simp [hb] at accepted
  | some B =>
      simp only [hb] at accepted
      split_ifs at accepted with ids
      cases hl : collectFin (fun b => projectScoredPredictions (B.evaluationSet expected b)
        (targets b) (ranks b) (scores b)) with
      | none => simp [hl] at accepted
      | some localPredictions =>
          simp only [hl] at accepted
          exact ⟨B, localPredictions, rfl, ids, (collectFin_eq_some _ _).mp hl,
            Option.some.inj accepted⟩

theorem accepted_rank_observation (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks scores =
      some predictions) :
    EmpiricalBatches.projectObservation expected sizes identifiers indices targets ranks =
      some predictions := by
  obtain ⟨B, localPredictions, hb, ids, hl, hp⟩ :=
    projectObservation_sound _ _ _ _ _ _ _ _ accepted
  have rows : collectFin (fun b => projectPredictions (B.evaluationSet expected b)
      (targets b) (ranks b)) = some localPredictions := by
    apply (collectFin_eq_some _ _).mpr
    intro b
    exact (projectScoredPredictions_sound _ _ _ _ _ (hl b)).2.1
  simp only [EmpiricalBatches.projectObservation, hb, if_pos ids, rows]
  exact congrArg some hp

/-- Complete index coverage, original target/rank reads and finite score order
are consequences of the same successful observation check. -/
theorem observation_preserves_scored_rows (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks scores =
      some predictions) :
    ∃ B : BatchPartition n batches,
      projectPartition sizes indices = some B ∧ B.size = sizes ∧
      IdAgreement B expected identifiers ∧
      (∀ b, ScoreDomain (B.size b) classes (scores b) ∧
        ∃ values : Fin (B.size b) → Fin classes → Rat,
          (∀ i c, scoreValue (scores b) [i.val, c.val] = some (values i c)) ∧
          (∀ i, TopFiveSpec (values i) (predictions.rank (B.index ⟨b, i⟩)))) ∧
      (∀ b (i : Fin (B.size b)),
        nativeRead (indices b) n [i.val] = .ok (B.index ⟨b, i⟩) ∧
        nativeRead (targets b) classes [i.val] = .ok (expected.target (B.index ⟨b, i⟩)) ∧
        ∀ k : Fin 5, nativeRead (ranks b) classes [i.val, k.val] =
          .ok (predictions.rank (B.index ⟨b, i⟩) k)) := by
  obtain ⟨B, localPredictions, hb, ids, hl, hp⟩ :=
    projectObservation_sound _ _ _ _ _ _ _ _ accepted
  have partition := projectPartition_sound _ _ _ hb
  refine ⟨B, hb, partition.2.1, ids, ?_, ?_⟩
  · intro b
    obtain ⟨domain, _ranks, values, reads, ordered⟩ :=
      projectScoredPredictions_sound _ _ _ _ _ (hl b)
    refine ⟨domain, values, reads, ?_⟩
    intro i
    rw [← hp]
    simpa only [TopFiveSpec, B.combinedPredictions_rank] using ordered i
  · intro b i
    have rows := (projectPredictions_eq_some _ _ _ _).mp
      (projectScoredPredictions_sound _ _ _ _ _ (hl b)).2.1
    refine ⟨partition.2.2 b i, rows.2.1 i, ?_⟩
    intro k
    rw [← hp, B.combinedPredictions_rank]
    exact rows.2.2 i k

theorem observation_weighted_rate (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor)
    (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks scores =
      some predictions) (metric : ClassificationMetric) :
    ∃ (B : BatchPartition n batches) (localPredictions : ∀ b, RankedPredictions (B.size b) classes),
      projectPartition sizes indices = some B ∧
      (∀ b, projectScoredPredictions (B.evaluationSet expected b)
        (targets b) (ranks b) (scores b) = some (localPredictions b)) ∧
      B.suppliedAggregatePercent metric (B.evaluationSet expected) localPredictions =
        100 * (checkedCounts expected predictions).rate metric := by
  obtain ⟨B, localPredictions, hb, _ids, hl, hp⟩ :=
    projectObservation_sound _ _ _ _ _ _ _ _ accepted
  refine ⟨B, localPredictions, hb, hl, ?_⟩
  rw [← hp]
  exact B.suppliedAggregatePercent_eq_rate metric expected
    (B.evaluationSet expected) localPredictions (fun _ _ => ⟨rfl, rfl⟩)

def projectCounts (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor) : Option ClassificationCounts :=
  (projectObservation expected sizes identifiers indices targets ranks scores).map
    (checkedCounts expected)

theorem projectCounts_sound (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks scores : Fin batches → Tensor) (counts : ClassificationCounts)
    (accepted : projectCounts expected sizes identifiers indices targets ranks scores =
      some counts) :
    ∃ B : BatchPartition n batches,
      projectPartition sizes indices = some B ∧ counts.examples = n ∧
      counts.top1Errors = ∑ b, top1Tally (B.evaluationSet expected b) (ranks b) ∧
      counts.top5Errors = ∑ b, top5Tally (B.evaluationSet expected b) (ranks b) := by
  unfold projectCounts at accepted
  cases ho : projectObservation expected sizes identifiers indices targets ranks scores with
  | none => simp [ho] at accepted
  | some predictions =>
      have hr := accepted_rank_observation _ _ _ _ _ _ _ _ ho
      apply EmpiricalBatches.projectCounts_sound expected sizes identifiers indices targets ranks counts
      simpa only [EmpiricalBatches.projectCounts, hr, ho] using accepted

end AdamW.EmpiricalScoredBatches
