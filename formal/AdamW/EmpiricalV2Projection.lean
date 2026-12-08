import AdamW.EmpiricalV2Geometry

/-! Exact counts and losses from one explicitly selected typed payload.
Recomputed binary64 arithmetic and observed aggregate agreement are separate. -/

namespace AdamW.EmpiricalV2

open EmpiricalTensor EmpiricalClassification

/-- Derived identifier, with the digest grammar belonging to the future wire
boundary. No native identifier string is asserted to have been observed. -/
def evaluationId (e : Expected) (i : Fin e.evaluationSize) : String :=
  "[\"" ++ e.dataset.sha256 ++ "\",\"val\",\"" ++ toString (i.val + 1) ++ "\"]"

def readLabel (classes native : Nat) : Option (Fin classes) :=
  if h : 0 < native ∧ native ≤ classes then
    some ⟨native - 1, by omega⟩
  else none

def EvaluationChecks (e : Expected) (s : EvaluationSet e.evaluationSize e.classes) : Prop :=
  5 ≤ e.classes ∧ e.targets.length = e.evaluationSize ∧
  s.exampleId = evaluationId e ∧
  ∀ i, e.targets[i.val]? = some ((s.target i).val + 1)

instance (e : Expected) : DecidablePred (EvaluationChecks e) := fun _ => by
  unfold EvaluationChecks
  infer_instance

abbrev CheckedEvaluation (e : Expected) :=
  {s : EvaluationSet e.evaluationSize e.classes // EvaluationChecks e s}

def readEvaluation (e : Expected) : Option (EvaluationSet e.evaluationSize e.classes) := do
  let targets ← collectFin (fun i : Fin e.evaluationSize =>
    e.targets[i.val]?.bind (readLabel e.classes))
  if hn : 0 < e.evaluationSize then
    if hi : Function.Injective (evaluationId e) then
      some ⟨hn, evaluationId e, hi, targets⟩
    else none
  else none

def projectEvaluation (e : Expected) : Option (CheckedEvaluation e) :=
  certify (EvaluationChecks e) (readEvaluation e)

/-- Derived identifiers follow the checked index partition, never a separately
supplied identifier list that could be chosen to make observations pass. -/
def batchIdentifiers {e : Expected} {p : Pass} (d : CheckedPass e .test p)
    (s : EvaluationSet e.evaluationSize e.classes) (j : Fin (geometry e .test).jobs) :
    List String :=
  List.ofFn (fun i => (d.val.partition.evaluationSet s j).exampleId i)

structure CountsResult (e : Expected) (request : At) (entry : Entry) where
  selected : {c // CaptureChecks e request entry c}
  payload : Payload
  payload_read : selected.val.payload = some payload
  data : CheckedPass e .test payload.test
  evaluation : CheckedEvaluation e
  ranks : Fin (geometry e .test).jobs → Tensor
  ranks_read : ∀ j, (data.val.jobs j).ranks.atSite .score_topk_indices = some (ranks j)
  predictions : RankedPredictions e.evaluationSize e.classes
  projected : EmpiricalBatches.projectObservation evaluation.val
    (geometry e .test).jobSize (batchIdentifiers data evaluation.val)
    data.val.indices data.val.targets ranks = some predictions

def projectCounts (e : Expected) (request : At) (entry : Entry) :
    Option (CountsResult e request entry) := do
  let selected ← selectCapture e request entry
  match hp : selected.val.payload with
  | none => none
  | some payload => do
      let data ← projectPass e .test payload.test
      let evaluation ← projectEvaluation e
      match hr : collectFin (fun j => (data.val.jobs j).ranks.atSite .score_topk_indices) with
      | none => none
      | some ranks =>
          match hpred : EmpiricalBatches.projectObservation evaluation.val
              (geometry e .test).jobSize (batchIdentifiers data evaluation.val)
              data.val.indices data.val.targets ranks with
          | none => none
          | some predictions =>
              some ⟨selected, payload, hp, data, evaluation, ranks,
                (collectFin_eq_some _ _).mp hr, predictions, hpred⟩

def CountsResult.counts {e : Expected} {request : At} {entry : Entry}
    (r : CountsResult e request entry) : ClassificationCounts :=
  checkedCounts r.evaluation.val r.predictions

theorem projectCounts_examples (e : Expected) (request : At) (entry : Entry)
    (r : CountsResult e request entry) (_accepted : projectCounts e request entry = some r) :
    r.counts.examples = e.evaluationSize := rfl

theorem projectCounts_original_rows (e : Expected) (request : At) (entry : Entry)
    (r : CountsResult e request entry) (_accepted : projectCounts e request entry = some r) :
    ∃ B : Scoring.BatchPartition e.evaluationSize (geometry e .test).jobs,
      EmpiricalBatches.projectPartition (geometry e .test).jobSize r.data.val.indices = some B ∧
      B.size = (geometry e .test).jobSize ∧
      EmpiricalBatches.IdAgreement B r.evaluation.val (batchIdentifiers r.data r.evaluation.val) ∧
      (∀ j (i : Fin (B.size j)),
        nativeRead (r.data.val.indices j) e.evaluationSize [i.val] = .ok (B.index ⟨j, i⟩) ∧
        nativeRead (r.data.val.targets j) e.classes [i.val] =
          .ok (r.evaluation.val.target (B.index ⟨j, i⟩)) ∧
        ∀ k : Fin 5, nativeRead (r.ranks j) e.classes [i.val, k.val] =
          .ok (r.predictions.rank (B.index ⟨j, i⟩) k)) :=
  EmpiricalBatches.observation_preserves_rows _ _ _ _ _ _ _ r.projected

/-- The only scalar operand is the recorded binary64 criterion return.
Size is derived from the independent geometry. -/
def readLoss (size : Nat) (raw : Observation Scalar) : Option LossArithmetic.Input :=
  if hp : 0 < size then
    match raw.atSite .criterion_return with
    | none => none
    | some word =>
        match hd : BinaryFloat.toRat word with
        | none => none
        | some value => some ⟨size, word, value, hp, hd⟩
  else none

theorem readLoss_sound (size : Nat) (raw : Observation Scalar) (input : LossArithmetic.Input)
    (accepted : readLoss size raw = some input) :
    input.examples = size ∧ raw = .observed .criterion_return input.loss ∧
    BinaryFloat.toRat input.loss = some input.value := by
  unfold readLoss at accepted
  split_ifs at accepted with positive
  cases hw : raw.atSite .criterion_return with
  | none => simp [hw] at accepted
  | some word =>
      simp only [hw] at accepted
      split at accepted
      · cases accepted
      · cases Option.some.inj accepted
        exact ⟨rfl, (Observation.atSite_eq_some _ _ _).mp hw, by assumption⟩

theorem readLoss_rejects_absent (size : Nat) (raw : Observation Scalar)
    (missing : raw.atSite .criterion_return = none) : readLoss size raw = none := by
  by_cases h : 0 < size <;> simp [readLoss, h, missing]

theorem readLoss_acceptance (size : Nat) (raw : Observation Scalar) :
    (readLoss size raw).isSome = true ↔ 0 < size ∧
      ((raw.atSite .criterion_return).bind BinaryFloat.toRat).isSome = true := by
  by_cases positive : 0 < size
  · cases hw : raw.atSite .criterion_return with
    | none => simp [readLoss, positive, hw]
    | some word =>
        simp only [readLoss, dif_pos positive, hw, Option.bind_some]
        split <;> simp_all
  · simp [readLoss, positive]

structure LossResult (e : Expected) (request : At) (entry : Entry) where
  selected : {c // CaptureChecks e request entry c}
  payload : Payload
  payload_read : selected.val.payload = some payload
  train : Pass
  train_read : payload.train.atSite .pass_return = some train
  data : CheckedPass e .train train
  inputs : Fin (geometry e .train).jobs → LossArithmetic.Input
  inputs_read : ∀ j, readLoss ((geometry e .train).jobSize j) (data.val.jobs j).loss =
    some (inputs j)

def projectLoss (e : Expected) (request : At) (entry : Entry) :
    Option (LossResult e request entry) := do
  let selected ← selectCapture e request entry
  match hp : selected.val.payload with
  | none => none
  | some payload =>
      match ht : payload.train.atSite .pass_return with
      | none => none
      | some train => do
          let data ← projectPass e .train train
          match hi : collectFin (fun j =>
              readLoss ((geometry e .train).jobSize j) (data.val.jobs j).loss) with
          | none => none
          | some inputs =>
              some ⟨selected, payload, hp, train, ht, data, inputs,
                (collectFin_eq_some _ _).mp hi⟩

def LossResult.enqueueInputs {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) : List LossArithmetic.Input := List.ofFn r.inputs

def LossResult.consumedInputs {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) : List LossArithmetic.Input :=
  List.ofFn (fun c => r.inputs (r.data.val.consumption c))

def LossResult.mean {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) : Rat := LossArithmetic.exactMean r.consumedInputs

theorem LossResult.exact_permutation {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) :
    MatchedLoss.meanLoss (LossArithmetic.batches r.consumedInputs) =
      MatchedLoss.meanLoss (LossArithmetic.batches r.enqueueInputs) :=
  LossPermutation.meanLoss_ofFn_perm r.inputs LossArithmetic.Input.toBatchLoss
    r.data.val.consumption

theorem projectLoss_mean (e : Expected) (request : At) (entry : Entry)
    (r : LossResult e request entry) (_accepted : projectLoss e request entry = some r) :
    MatchedLoss.meanLoss (LossArithmetic.batches r.consumedInputs) = some r.mean ∧
    MatchedLoss.meanLoss (LossArithmetic.batches r.enqueueInputs) = some r.mean := by
  have nonempty : r.consumedInputs ≠ [] := by
    intro h
    have hn := congrArg List.length h
    simp only [LossResult.consumedInputs, List.length_ofFn, List.length_nil] at hn
    exact (Nat.ne_of_gt r.data.jobs_positive) hn
  have hm := LossArithmetic.exactMean_eq_meanLoss r.consumedInputs nonempty
  exact ⟨hm, r.exact_permutation.symm.trans hm⟩

private theorem totalExamples_map (inputs : List LossArithmetic.Input) :
    LossArithmetic.totalExamples inputs = (inputs.map LossArithmetic.Input.examples).sum := by
  induction inputs with
  | nil => rfl
  | cons input rest ih => simp [LossArithmetic.totalExamples, ih]

theorem projectLoss_sizes_total (e : Expected) (request : At) (entry : Entry)
    (r : LossResult e request entry) (_accepted : projectLoss e request entry = some r) :
    (∀ j, (r.inputs j).examples = (geometry e .train).jobSize j) ∧
    LossArithmetic.totalExamples r.consumedInputs = e.trainingSize := by
  have sizes : ∀ j, (r.inputs j).examples = (geometry e .train).jobSize j :=
    fun j => (readLoss_sound _ _ _ (r.inputs_read j)).1
  refine ⟨sizes, ?_⟩
  have partitionSizes := (EmpiricalBatches.projectPartition_sound _ _ _
    r.data.val.partition_checked).2.1
  have total : (∑ j, (geometry e .train).jobSize j) = e.trainingSize := by
    rw [← partitionSizes]
    exact r.data.val.partition.total_size
  calc
    LossArithmetic.totalExamples r.consumedInputs =
        MatchedLoss.totalExamples (LossArithmetic.batches r.consumedInputs) :=
      (LossArithmetic.batches_total _).symm
    _ = MatchedLoss.totalExamples (LossArithmetic.batches r.enqueueInputs) :=
      LossPermutation.totalExamples_ofFn_perm r.inputs LossArithmetic.Input.toBatchLoss
        r.data.val.consumption
    _ = LossArithmetic.totalExamples r.enqueueInputs := LossArithmetic.batches_total _
    _ = ∑ j, (r.inputs j).examples := by
      simp [totalExamples_map, LossResult.enqueueInputs, List.map_ofFn, List.sum_ofFn]
    _ = e.trainingSize := by simpa only [sizes] using total

/-- Every word here is a recomputed model intermediate, not an observation. -/
def derivedSteps : LossArithmetic.State → List LossArithmetic.Input →
    List LossArithmetic.StepWords
  | _, [] => []
  | state, input :: rest =>
      let next := LossArithmetic.advance state input
      ⟨state, LossArithmetic.replayBatch input, next⟩ :: derivedSteps next rest

def LossResult.recomputedNative {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) : Scalar := LossArithmetic.replayFinal r.consumedInputs

/-- Optional agreement with the observed aggregate, including the existing
model's finite-intermediate and exact-count checks. Exact mean does not call it. -/
def LossResult.checkNative {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) : Option LossArithmetic.Result := do
  let observed ← r.train.nativeLoss.atSite .pass_return
  LossArithmetic.checkLoss r.consumedInputs
    (derivedSteps LossArithmetic.initial r.consumedInputs) observed

theorem checkNative_consumption_order {e : Expected} {request : At} {entry : Entry}
    (r : LossResult e request entry) (native : LossArithmetic.Result)
    (accepted : r.checkNative = some native) :
    ∃ observed, r.train.nativeLoss = .observed .pass_return observed ∧
      observed = LossArithmetic.replayFinal
        (List.ofFn (fun c => r.inputs (r.data.val.consumption c))) ∧
      native.discrepancy = native.value - native.exact := by
  unfold LossResult.checkNative at accepted
  cases ho : r.train.nativeLoss.atSite .pass_return with
  | none => simp [ho] at accepted
  | some observed =>
      simp only [ho, Option.bind_some] at accepted
      have hs := LossArithmetic.checkLoss_sound _ _ _ _ accepted
      exact ⟨observed, (Observation.atSite_eq_some _ _ _).mp ho, hs.2.2.1,
        hs.2.2.2.2.2.2.1⟩

end AdamW.EmpiricalV2
