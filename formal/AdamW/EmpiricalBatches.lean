import AdamW.EmpiricalClassification
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.Sigma

/-! Construct complete batch coverage from supplied native global-index storage.
The expected evaluation set remains independent of the observed target tensors.
All original batch rows and returned rank positions are retained. -/

namespace AdamW.EmpiricalBatches

open EmpiricalTensor EmpiricalClassification Scoring

variable {n classes batches : Nat}

def partitionFromIndices (sizes : Fin batches → Nat)
    (positive : ∀ b, 0 < sizes b)
    (index : (Σ b : Fin batches, Fin (sizes b)) → Fin n)
    (bijective : Function.Bijective index) : BatchPartition n batches where
  size := sizes
  positive := positive
  index :=
    { toFun := index
      invFun := Fintype.bijInv bijective
      left_inv := Fintype.leftInverse_bijInv bijective
      right_inv := Fintype.rightInverse_bijInv bijective }

def IndexDomain (sizes : Fin batches → Nat) (indices : Fin batches → Tensor) : Prop :=
  ∀ b, WellFormed (indices b) ∧
    RoleCompatible (indices b).descriptor (.indices (sizes b)) ∧ Contiguous (indices b)

instance (sizes : Fin batches → Nat) (indices : Fin batches → Tensor) :
    Decidable (IndexDomain sizes indices) := by
  unfold IndexDomain
  infer_instance

/-- Decode every original one-based global index, then check exact coverage.
An absent, duplicated or out-of-range position is not filled or replaced. -/
def projectPartition (sizes : Fin batches → Nat) (indices : Fin batches → Tensor) :
    Option (BatchPartition n batches) :=
  if domain : (∀ b, 0 < sizes b) ∧ IndexDomain sizes indices then
    match collectFin (fun b => targetValues (indices b) (sizes b) n) with
    | none => none
    | some values =>
        let index := fun p : (Σ b : Fin batches, Fin (sizes b)) => values p.1 p.2
        if bijective : Function.Bijective index then
          some (partitionFromIndices sizes domain.1 index bijective)
        else none
  else none

theorem projectPartition_sound (sizes : Fin batches → Nat)
    (indices : Fin batches → Tensor) (B : BatchPartition n batches)
    (accepted : projectPartition sizes indices = some B) :
    IndexDomain sizes indices ∧ B.size = sizes ∧
      (∀ b (i : Fin (B.size b)),
        nativeRead (indices b) n [i.val] = .ok (B.index ⟨b, i⟩)) := by
  unfold projectPartition at accepted
  split_ifs at accepted with domain
  cases hv : collectFin (fun b => targetValues (indices b) (sizes b) n) with
  | none => simp [hv] at accepted
  | some values =>
      simp only [hv] at accepted
      split_ifs at accepted with bijective
      have he := Option.some.inj accepted
      cases he
      refine ⟨domain.2, rfl, ?_⟩
      intro b i
      exact (targetValues_eq_some _ _).mp ((collectFin_eq_some _ _).mp hv b) i

/-- This exact-once conclusion follows from the checked index map. -/
theorem projectPartition_coverage (sizes : Fin batches → Nat)
    (indices : Fin batches → Tensor) (B : BatchPartition n batches)
    (_accepted : projectPartition sizes indices = some B) (i : Fin n) :
    ∃! p : (Σ b : Fin batches, Fin (B.size b)), B.index p = i := by
  refine ⟨B.index.symm i, B.index.apply_symm_apply i, ?_⟩
  intro p hp
  exact B.index.injective (hp.trans (B.index.apply_symm_apply i).symm)

/-- Exact coverage stated directly in terms of original native index reads. -/
theorem projectPartition_native_coverage (sizes : Fin batches → Nat)
    (indices : Fin batches → Tensor) (B : BatchPartition n batches)
    (accepted : projectPartition sizes indices = some B) (i : Fin n) :
    ∃! p : (Σ b : Fin batches, Fin (B.size b)),
      nativeRead (indices p.1) n [p.2.val] = .ok i := by
  have reads := (projectPartition_sound _ _ _ accepted).2.2
  refine ⟨B.index.symm i, ?_, ?_⟩
  · dsimp only
    rw [reads]
    exact congrArg Except.ok (B.index.apply_symm_apply i)
  · intro p hp
    rw [reads] at hp
    have he : B.index p = i := Except.ok.inj hp
    exact B.index.injective (he.trans (B.index.apply_symm_apply i).symm)

def IdAgreement (B : BatchPartition n batches) (expected : EvaluationSet n classes)
    (identifiers : Fin batches → List String) : Prop :=
  ∀ b, (identifiers b).length = B.size b ∧
    ∀ i : Fin (B.size b),
      (identifiers b)[i.val]? = some ((B.evaluationSet expected b).exampleId i)

instance (B : BatchPartition n batches) (expected : EvaluationSet n classes)
    (identifiers : Fin batches → List String) :
    Decidable (IdAgreement B expected identifiers) := by
  unfold IdAgreement
  infer_instance

def projectObservation (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) : Option (RankedPredictions n classes) :=
  match projectPartition sizes indices with
  | none => none
  | some B =>
      if IdAgreement B expected identifiers then
        match collectFin (fun b =>
          projectPredictions (B.evaluationSet expected b) (targets b) (ranks b)) with
        | none => none
        | some predictions => some (B.combinedPredictions predictions)
      else none

theorem projectObservation_sound (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks =
      some predictions) :
    ∃ (B : BatchPartition n batches) (localPredictions : ∀ b, RankedPredictions (B.size b) classes),
      projectPartition sizes indices = some B ∧ IdAgreement B expected identifiers ∧
      (∀ b, projectPredictions (B.evaluationSet expected b) (targets b) (ranks b) =
        some (localPredictions b)) ∧ B.combinedPredictions localPredictions = predictions := by
  unfold projectObservation at accepted
  cases hb : projectPartition sizes indices with
  | none => simp [hb] at accepted
  | some B =>
      simp only [hb] at accepted
      split_ifs at accepted with ids
      cases hl : collectFin (fun b =>
        projectPredictions (B.evaluationSet expected b) (targets b) (ranks b)) with
      | none => simp [hl] at accepted
      | some localPredictions =>
          simp only [hl] at accepted
          exact ⟨B, localPredictions, rfl, ids, (collectFin_eq_some _ _).mp hl,
            Option.some.inj accepted⟩

theorem observation_preserves_rows (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks =
      some predictions) :
    ∃ B : BatchPartition n batches,
      projectPartition sizes indices = some B ∧ B.size = sizes ∧
      IdAgreement B expected identifiers ∧
      (∀ b (i : Fin (B.size b)),
        nativeRead (indices b) n [i.val] = .ok (B.index ⟨b, i⟩) ∧
        nativeRead (targets b) classes [i.val] = .ok (expected.target (B.index ⟨b, i⟩)) ∧
        ∀ k : Fin 5, nativeRead (ranks b) classes [i.val, k.val] =
          .ok (predictions.rank (B.index ⟨b, i⟩) k)) := by
  obtain ⟨B, localPredictions, hb, ids, hl, hp⟩ :=
    projectObservation_sound _ _ _ _ _ _ _ accepted
  have partition := projectPartition_sound _ _ _ hb
  refine ⟨B, hb, partition.2.1, ids, ?_⟩
  intro b i
  have rows := (projectPredictions_eq_some _ _ _ _).mp (hl b)
  refine ⟨partition.2.2 b i, rows.2.1 i, ?_⟩
  intro k
  rw [← hp, B.combinedPredictions_rank]
  exact rows.2.2 i k

theorem observation_weighted_rate (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectObservation expected sizes identifiers indices targets ranks =
      some predictions) (metric : ClassificationMetric) :
    ∃ (B : BatchPartition n batches) (localPredictions : ∀ b, RankedPredictions (B.size b) classes),
      projectPartition sizes indices = some B ∧
      (∀ b, projectPredictions (B.evaluationSet expected b) (targets b) (ranks b) =
        some (localPredictions b)) ∧
      B.suppliedAggregatePercent metric (B.evaluationSet expected) localPredictions =
        100 * (checkedCounts expected predictions).rate metric := by
  obtain ⟨B, localPredictions, hb, _ids, hl, hp⟩ :=
    projectObservation_sound _ _ _ _ _ _ _ accepted
  refine ⟨B, localPredictions, hb, hl, ?_⟩
  rw [← hp]
  exact B.suppliedAggregatePercent_eq_rate metric expected
    (B.evaluationSet expected) localPredictions (fun _ _ => ⟨rfl, rfl⟩)

def projectCounts (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) : Option ClassificationCounts :=
  (projectObservation expected sizes identifiers indices targets ranks).map (checkedCounts expected)

theorem projectCounts_sound (expected : EvaluationSet n classes)
    (sizes : Fin batches → Nat) (identifiers : Fin batches → List String)
    (indices targets ranks : Fin batches → Tensor) (counts : ClassificationCounts)
    (accepted : projectCounts expected sizes identifiers indices targets ranks = some counts) :
    ∃ B : BatchPartition n batches,
      projectPartition sizes indices = some B ∧ counts.examples = n ∧
      counts.top1Errors = ∑ b, top1Tally (B.evaluationSet expected b) (ranks b) ∧
      counts.top5Errors = ∑ b, top5Tally (B.evaluationSet expected b) (ranks b) := by
  unfold projectCounts at accepted
  cases ho : projectObservation expected sizes identifiers indices targets ranks with
  | none => simp [ho] at accepted
  | some predictions =>
      have hc : checkedCounts expected predictions = counts := by simpa [ho] using accepted
      rw [← hc]
      obtain ⟨B, localPredictions, hb, _ids, hl, hp⟩ :=
        projectObservation_sound _ _ _ _ _ _ _ ho
      refine ⟨B, hb, rfl, ?_, ?_⟩
      · have he := B.sum_supplied_errorCount .top1 expected (B.evaluationSet expected)
          localPredictions (fun _ _ => ⟨rfl, rfl⟩)
        rw [hp] at he
        change (∑ b, (checkedCounts (B.evaluationSet expected b)
          (localPredictions b)).top1Errors) = (checkedCounts expected predictions).top1Errors at he
        rw [← he]
        exact Finset.sum_congr rfl (fun b _ => projected_top1Errors _ _ _ _ (hl b))
      · have he := B.sum_supplied_errorCount .top5 expected (B.evaluationSet expected)
          localPredictions (fun _ _ => ⟨rfl, rfl⟩)
        rw [hp] at he
        change (∑ b, (checkedCounts (B.evaluationSet expected b)
          (localPredictions b)).top5Errors) = (checkedCounts expected predictions).top5Errors at he
        rw [← he]
        exact Finset.sum_congr rfl (fun b _ => projected_top5Errors _ _ _ _ (hl b))

end AdamW.EmpiricalBatches
