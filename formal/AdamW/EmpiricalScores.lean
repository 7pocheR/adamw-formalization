import AdamW.EmpiricalClassification

/-! Finite score-order checking for the supplied binary32 matrix entering top-k.
The values are decoded from that matrix, not recomputed exact crop sums. -/

namespace AdamW.EmpiricalScores

open EmpiricalTensor EmpiricalClassification

variable {n classes : Nat}

def scoreValue (tensor : Tensor) (index : List Nat) : Option Rat :=
  match initialRead tensor index with
  | .ok word => elementRat tensor.descriptor.dtype word
  | .error _ => none

theorem scoreValue_sound {tensor : Tensor} {index : List Nat} {value : Rat}
    (accepted : scoreValue tensor index = some value) :
    Contiguous tensor ∧ ∃ word : Element tensor.descriptor.dtype,
      readElement tensor index = .ok word ∧
      encodeLittleEndian tensor.descriptor.dtype.width word.toNat =
        elementBytes tensor (address tensor.descriptor index) ∧
      elementRat tensor.descriptor.dtype word = some value := by
  unfold scoreValue initialRead at accepted
  split_ifs at accepted with contiguous
  cases hr : readElement tensor index with
  | error reason => simp [hr] at accepted
  | ok word =>
      simp only [hr] at accepted
      exact ⟨contiguous, word, rfl, (readElement_sound hr).2.2.2, accepted⟩

def scoreValues (tensor : Tensor) (n classes : Nat) :
    Option (Fin n → Fin classes → Rat) :=
  collectFin (fun i => collectFin (fun c => scoreValue tensor [i.val, c.val]))

theorem scoreValues_eq_some (tensor : Tensor) (values : Fin n → Fin classes → Rat) :
    scoreValues tensor n classes = some values ↔
      ∀ i c, scoreValue tensor [i.val, c.val] = some (values i c) := by
  simp only [scoreValues, collectFin_eq_some]

def ScoreDomain (n classes : Nat) (scores : Tensor) : Prop :=
  WellFormed scores ∧ RoleCompatible scores.descriptor (.scores n classes) ∧
    Contiguous scores

instance (scores : Tensor) : Decidable (ScoreDomain n classes scores) := by
  unfold ScoreDomain
  infer_instance

/-- Check the original rank tuple against the original supplied finite scores.
Score ties permit multiple tuples; the accepted tuple is never replaced. -/
def projectScoredPredictions (set : EvaluationSet n classes)
    (targets ranks scores : Tensor) : Option (RankedPredictions n classes) :=
  if ScoreDomain n classes scores then
    match projectPredictions set targets ranks, scoreValues scores n classes with
    | some predictions, some values =>
        if ∀ i, Scoring.TopFiveSpec (values i) (predictions.rank i) then
          some predictions
        else none
    | _, _ => none
  else none

theorem projectScoredPredictions_sound (set : EvaluationSet n classes)
    (targets ranks scores : Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectScoredPredictions set targets ranks scores = some predictions) :
    ScoreDomain n classes scores ∧
      projectPredictions set targets ranks = some predictions ∧
      ∃ values : Fin n → Fin classes → Rat,
        (∀ i c, scoreValue scores [i.val, c.val] = some (values i c)) ∧
        (∀ i, Scoring.TopFiveSpec (values i) (predictions.rank i)) := by
  unfold projectScoredPredictions at accepted
  split_ifs at accepted with domain
  cases hp : projectPredictions set targets ranks with
  | none => simp [hp] at accepted
  | some result =>
      cases hs : scoreValues scores n classes with
      | none => simp [hp, hs] at accepted
      | some values =>
          simp only [hp, hs] at accepted
          split_ifs at accepted with ordered
          have he := Option.some.inj accepted
          subst result
          exact ⟨domain, rfl, values, (scoreValues_eq_some _ _).mp hs, ordered⟩

theorem projectScoredPredictions_counts (set : EvaluationSet n classes)
    (targets ranks scores : Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectScoredPredictions set targets ranks scores = some predictions) :
    (checkedCounts set predictions).top1Errors = top1Tally set ranks ∧
      (checkedCounts set predictions).top5Errors = top5Tally set ranks := by
  have hp := (projectScoredPredictions_sound _ _ _ _ _ accepted).2.1
  exact ⟨projected_top1Errors _ _ _ _ hp, projected_top5Errors _ _ _ _ hp⟩

/-- Each order-checked score is the value of its original storage slice. -/
theorem projectScoredPredictions_score_bytes (set : EvaluationSet n classes)
    (targets ranks scores : Tensor) (predictions : RankedPredictions n classes)
    (accepted : projectScoredPredictions set targets ranks scores = some predictions) :
    scores.descriptor.dtype = .binary32 ∧
    ∃ values : Fin n → Fin classes → Rat,
      (∀ i, Scoring.TopFiveSpec (values i) (predictions.rank i)) ∧
      (∀ i c, ∃ word : Element scores.descriptor.dtype,
        readElement scores [i.val, c.val] = .ok word ∧
        encodeLittleEndian scores.descriptor.dtype.width word.toNat =
          elementBytes scores (address scores.descriptor [i.val, c.val]) ∧
        elementRat scores.descriptor.dtype word = some (values i c)) := by
  obtain ⟨domain, _ranks, values, reads, ordered⟩ :=
    projectScoredPredictions_sound _ _ _ _ _ accepted
  refine ⟨domain.2.1.1, values, ordered, ?_⟩
  intro i c
  exact (scoreValue_sound (reads i c)).2

end AdamW.EmpiricalScores
