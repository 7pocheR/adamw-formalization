import AdamW.ExecutionLoadedGrid
import AdamW.EmpiricalV2Projection

/-!
# Import of version-2 captures into the execution interface

The empirical interchange format, version 2 (`adamw-empirical/2`), records every
checkpoint of every run as an entry whose retained captures hold a test pass and
a training pass. For one explicitly selected capture the production projections
read the consumed quantities: `EmpiricalV2.projectCounts` reads the ranked test
predictions from the `score_topk_indices` tensors of the test pass, placed by the
checked partition of its `loader_indices` tensors, on the evaluation set of
`EmpiricalV2.projectEvaluation`; `EmpiricalV2.projectLoss` reads the exact
training losses from the binary64 words observed at `criterion_return` in the
training pass observed at `pass_return`, with batch sizes derived from the
declared training geometry, in the consumption order of that pass.

This module carries such captures into the values of the execution interface.

* `readEpoch` reads a checkpoint epoch from the binary64 word observed at
  `pass_call`, the epoch argument received by the pass. Only a word whose exact
  value is a natural number is accepted; no other word is converted.
* `importCheckpoint e request entry` is the checkpoint of the requested capture:
  the epoch observed at `pass_call` by the training pass, which must equal the
  one observed by the test pass; the batch records (`LossArithmetic.batches`)
  of the consumed loss inputs of `projectLoss`; and the predictions of
  `projectCounts`. The capture must have returned without an evaluation error
  (`CaptureComplete`), which excludes the version-2 statuses `failed` and
  `partial` as far as the typed records decide them. It is `none` when either
  projection rejects the capture, when the capture is not complete in this
  sense, or when an epoch is missing, not a natural number, or different in the
  two passes.
* `RunCaptures` names one run of one Observed document: the document
  identifier, the segment contexts of the run, the one segment index of the
  selected captures, the version-2 run key and, for the checkpoint indices
  `0, 1, ...`, the selected capture position and the supplied entry. The caller
  selects the captures; the import records the positions and checks them.
  `importRun e run` is the observation of the run: every entry must belong to
  the run's document and segment contexts and every selected capture to its
  segment (`RunCaptures.Belongs`), the run's experiment must be the declared
  one and the list must not be empty. It is `none` as soon as one capture is
  rejected.
* `ImportDesignation` holds the designation parameters: a context whose
  training-set size, test-set size and number of classes are those of the
  version-2 declaration, base options, nominal grid, supplied coordinate tokens
  with their loaded binary64 values, and each seed identifier's designated
  value. `ImportDesignation.Agrees` is the
  agreement of the designation with the declaration that the typed records
  decide: the designated test set satisfies `EmpiricalV2.EvaluationChecks`
  (the identifiers `EmpiricalV2.evaluationId` and the declared targets), and the
  designated batch size and number of evaluation crops are the declared ones.
  Key-based assembly additionally checks that loaded axis values are distinct;
  nominal uniqueness alone does not establish that property.
* `importKeyed e des run` is the imported run with its provenance
  (`ImportedRun`: document, Expected reference, segment and capture positions)
  and with the run key that the designation gives to its grid cell and seed
  value. The key contains loaded values, not nominal decimal rationals.
  It requires `ImportDesignation.Agrees` and one checkpoint per
  configured epoch. `importGrid` imports the runs of one Observed document.

Field preservation: every consumed quantity of an imported observation is the
decoded version-2 value (`importCheckpoint_fields`, `importCheckpoint_losses`,
`importCheckpoint_rows`, `importRun_checkpoints`, `importKeyed_fields`); the
classification counts and the exact mean loss that the projections report are
those computed from the imported checkpoint (`importCheckpoint_counts_loss`),
and on the designated test set (`importKeyed_counts`). Identities: every
imported entry carries the run key with its checkpoint index, the declared
Expected reference, purpose and experiment, the run's Observed document
identifier and segment contexts, and a selected capture in the run's segment
(`importCheckpoint_records`, `importRun_identity`); an imported run records its
provenance (`importKeyed_fields`); runs of one grid come from one document and
one declaration (`importGrid_provenance`, `importGrid_assembled`); the key
determines the grid cell and the seed value (`importKeyed_key_eq`). Rejection:
a capture under another key, an absent capture, a capture without payload, a
failed or partial capture, a payload without training pass, a missing epoch
word, a training batch without loss word, a test batch without rank tensor, an
entry of another document or with other segment contexts, a capture of another
segment, a run of another experiment, an empty run, a designation that
disagrees with the declaration, and a run with fewer or more checkpoints than
configured epochs give no observation (`importCheckpoint_none_of_absent` and the
following statements, `importRun_none_of_document`, `importRun_none_of_segment`,
`importRun_mixed_documents`, `importRun_mixed_segments`,
`importKeyed_none_of_disagreement`, `importKeyed_none_of_length`).

Open (not established here; the same list as the interface document): a reader
of whole Observed and Expected documents into these typed records; the start
of the selected segment (fresh, as `Options.Interpreted` requires) and any
restore relation; the version-2 attachment requirements of the status
`complete` beyond return without evaluation error; the agreement of the
designated options, grid and seed values with the declared coordinates, seeds,
method, convention and conditions and with the values observed at
`options_after_parse`; the agreement of the designated input's training set and
the declared dataset and preprocessing references; the relation of the observed
epochs to the declared checkpoints; the consistency of pass identifiers and
update ordinals across the selected captures; and the production premise,
including the delivered batches of a choice trace.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign MatchedLoss EmpiricalTensor

/-! ## Epochs -/

/-- The checkpoint epoch read from the binary64 word observed at `pass_call`:
only a word whose exact value is a natural number is accepted. -/
def readEpoch (raw : EmpiricalV2.Observation EmpiricalV2.Scalar) : Option ℕ :=
  match raw.atSite .pass_call with
  | none => none
  | some word =>
      match BinaryFloat.toRat word with
      | none => none
      | some q => if q = ((q.num.toNat : ℕ) : ℚ) then some q.num.toNat else none

/-- An accepted epoch is the exact value of the word observed at `pass_call`. -/
theorem readEpoch_sound {raw : EmpiricalV2.Observation EmpiricalV2.Scalar} {k : ℕ}
    (h : readEpoch raw = some k) :
    ∃ word : EmpiricalV2.Scalar, raw = .observed .pass_call word ∧
      BinaryFloat.toRat word = some (k : ℚ) := by
  unfold readEpoch at h
  cases hw : raw.atSite .pass_call with
  | none => simp [hw] at h
  | some word =>
      cases hq : BinaryFloat.toRat word with
      | none => simp [hw, hq] at h
      | some q =>
          simp only [hw, hq] at h
          by_cases hc : q = ((q.num.toNat : ℕ) : ℚ)
          · rw [ite_eq_left hc] at h
            cases h
            exact ⟨word, (EmpiricalV2.Observation.atSite_eq_some _ _ _).mp hw,
              hq.trans (congrArg some hc)⟩
          · rw [ite_eq_right hc] at h
            cases h

/-! ## One checkpoint -/

/-- A capture is complete for the import when it returned without an evaluation
error. By the version-2 status rules this excludes the statuses `failed`
(evaluation error) and `partial` (started without return); the attachment
requirements of the status `complete` are not part of the typed records. -/
def CaptureComplete (c : EmpiricalV2.Capture) : Prop :=
  c.returned = true ∧ c.evaluationError = false

instance (c : EmpiricalV2.Capture) : Decidable (CaptureComplete c) := by
  unfold CaptureComplete
  infer_instance

/-- The imported checkpoint of the requested capture: the epoch observed at
`pass_call` (equal in the training and the test pass), the batch records of the
consumed loss inputs, and the ranked test predictions; only for a complete
capture. -/
def importCheckpoint (e : EmpiricalV2.Expected) (request : EmpiricalV2.At)
    (entry : EmpiricalV2.Entry) : Option (ℕ × CheckpointObservation e.evaluationSize e.classes) :=
  match EmpiricalV2.projectCounts e request entry, EmpiricalV2.projectLoss e request entry with
  | some counts, some loss =>
      if CaptureComplete counts.selected.val then
        match readEpoch loss.train.epoch, readEpoch counts.payload.test.epoch with
        | some k, some k' =>
            if k = k' then
              some (k, ⟨LossArithmetic.batches loss.consumedInputs, counts.predictions⟩)
            else none
        | _, _ => none
      else none
  | _, _ => none

/-- An imported checkpoint is made of the results of the two production
projections of the requested capture and of the epochs observed by its two
passes, and the capture is complete. -/
theorem importCheckpoint_fields {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    ∃ (counts : EmpiricalV2.CountsResult e request entry)
      (loss : EmpiricalV2.LossResult e request entry),
      EmpiricalV2.projectCounts e request entry = some counts ∧
      EmpiricalV2.projectLoss e request entry = some loss ∧
      c.predictions = counts.predictions ∧
      c.batches = LossArithmetic.batches loss.consumedInputs ∧
      readEpoch loss.train.epoch = some k ∧ readEpoch counts.payload.test.epoch = some k ∧
      CaptureComplete counts.selected.val := by
  unfold importCheckpoint at h
  cases hc : EmpiricalV2.projectCounts e request entry with
  | none => simp [hc] at h
  | some counts =>
      cases hl : EmpiricalV2.projectLoss e request entry with
      | none => simp [hc, hl] at h
      | some loss =>
          simp only [hc, hl] at h
          by_cases hs : CaptureComplete counts.selected.val
          · rw [ite_eq_left hs] at h
            cases he : readEpoch loss.train.epoch with
            | none => simp [he] at h
            | some k₁ =>
                cases he' : readEpoch counts.payload.test.epoch with
                | none => simp [he, he'] at h
                | some k₂ =>
                    simp only [he, he'] at h
                    by_cases hk : k₁ = k₂
                    · rw [ite_eq_left hk] at h
                      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
                      exact ⟨counts, loss, rfl, rfl, rfl, rfl, he,
                        he'.trans (congrArg some hk.symm), hs⟩
                    · rw [ite_eq_right hk] at h
                      cases h
          · rw [ite_eq_right hs] at h
            cases h

/-- Every batch of a checked pass is one of its jobs. -/
private theorem mem_jobs {e : EmpiricalV2.Expected} {kind : EmpiricalV2.PassKind}
    {p : EmpiricalV2.Pass} (d : EmpiricalV2.CheckedPass e kind p) {batch : EmpiricalV2.Batch}
    (hb : batch ∈ p.batches) : ∃ j, d.val.jobs j = batch := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  have hlen : p.batches.length = (EmpiricalV2.geometry e kind).jobs :=
    d.property.1.2.2.2.2.2.2.2.2
  have hj : p.batches[i]? = some (d.val.jobs ⟨i, Nat.lt_of_lt_of_eq hi hlen⟩) :=
    (d.property.2.1.1 ⟨i, Nat.lt_of_lt_of_eq hi hlen⟩).1
  rw [List.getElem?_eq_getElem hi] at hj
  exact ⟨_, (Option.some.inj hj).symm⟩

/-- The records behind an imported checkpoint: the entry carries the requested
key under the declared Expected reference, purpose and experiment; the
requested capture exists and has a payload; the payload records a training
pass at `pass_return`; both passes record at `pass_call` a word whose exact
value is the epoch; every training batch records at `criterion_return` a word
with an exact value; every test batch records a rank tensor at
`score_topk_indices`; and the capture returned without an evaluation error.
The Observed document identifier is not compared here; `importRun` compares
it. -/
theorem importCheckpoint_records {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    entry.key = request.key ∧ request.key.experiment = e.experiment ∧
      entry.expected = e.document ∧ entry.purpose = e.purpose ∧
      ∃ (capture : EmpiricalV2.Capture) (payload : EmpiricalV2.Payload) (train : EmpiricalV2.Pass),
        entry.captures[request.capture]? = some capture ∧ capture.payload = some payload ∧
        payload.train = .observed .pass_return train ∧
        (∃ word : EmpiricalV2.Scalar, train.epoch = .observed .pass_call word ∧
          BinaryFloat.toRat word = some (k : ℚ)) ∧
        (∃ word : EmpiricalV2.Scalar, payload.test.epoch = .observed .pass_call word ∧
          BinaryFloat.toRat word = some (k : ℚ)) ∧
        (∀ batch ∈ train.batches, ∃ word : EmpiricalV2.Scalar,
          batch.loss = .observed .criterion_return word ∧ BinaryFloat.toRat word ≠ none) ∧
        (∀ batch ∈ payload.test.batches, ∃ t : Tensor,
          batch.ranks = .observed .score_topk_indices t) ∧
        capture.returned = true ∧ capture.evaluationError = false := by
  obtain ⟨counts, loss, _, _, _, _, he, he', hs⟩ := importCheckpoint_fields h
  have hsel : counts.selected.val = loss.selected.val := by
    have h₂ := loss.selected.property.2.2.2.2.1
    rw [counts.selected.property.2.2.2.2.1] at h₂
    exact Option.some.inj h₂
  have hpay : counts.payload = loss.payload := by
    have h₁ := counts.payload_read
    rw [hsel, loss.payload_read] at h₁
    exact (Option.some.inj h₁).symm
  have hranks : ∀ batch ∈ counts.payload.test.batches, ∃ t : Tensor,
      batch.ranks = .observed .score_topk_indices t := by
    intro batch hb
    obtain ⟨j, rfl⟩ := mem_jobs counts.data hb
    exact ⟨counts.ranks j, (EmpiricalV2.Observation.atSite_eq_some _ _ _).mp (counts.ranks_read j)⟩
  have hlosses : ∀ batch ∈ loss.train.batches, ∃ word : EmpiricalV2.Scalar,
      batch.loss = .observed .criterion_return word ∧ BinaryFloat.toRat word ≠ none := by
    intro batch hb
    obtain ⟨j, rfl⟩ := mem_jobs loss.data hb
    obtain ⟨_, hw, hd⟩ := EmpiricalV2.readLoss_sound _ _ _ (loss.inputs_read j)
    exact ⟨(loss.inputs j).loss, hw, by rw [hd]; exact Option.some_ne_none _⟩
  rw [hpay] at he' hranks
  rw [hsel] at hs
  exact ⟨counts.selected.property.2.2.1, counts.selected.property.2.2.2.1,
    counts.selected.property.1, counts.selected.property.2.1,
    loss.selected.val, loss.payload, loss.train, loss.selected.property.2.2.2.2.1,
    loss.payload_read, (EmpiricalV2.Observation.atSite_eq_some _ _ _).mp loss.train_read,
    readEpoch_sound he, readEpoch_sound he', hlosses, hranks, hs.1, hs.2⟩

/-- The batch records of an imported checkpoint are, in consumption order, the
derived job sizes and the exact values of the `criterion_return` words of the
training jobs, which are the batches of the training pass recorded in the
requested capture. -/
theorem importCheckpoint_losses {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    ∃ loss : EmpiricalV2.LossResult e request entry,
      EmpiricalV2.projectLoss e request entry = some loss ∧
      entry.captures[request.capture]? = some loss.selected.val ∧
      loss.selected.val.payload = some loss.payload ∧
      loss.payload.train = .observed .pass_return loss.train ∧
      c.batches = List.ofFn (fun p => (loss.inputs (loss.data.val.consumption p)).toBatchLoss) ∧
      loss.train.consumption = List.ofFn (fun p => (loss.data.val.consumption p).val) ∧
      ∀ j : Fin (EmpiricalV2.geometry e .train).jobs,
        loss.train.batches[j.val]? = some (loss.data.val.jobs j) ∧
        (loss.inputs j).examples = (EmpiricalV2.geometry e .train).jobSize j ∧
        (loss.data.val.jobs j).loss = .observed .criterion_return (loss.inputs j).loss ∧
        BinaryFloat.toRat (loss.inputs j).loss = some (loss.inputs j).value := by
  obtain ⟨_, loss, _, hl, _, hb, _, _, _⟩ := importCheckpoint_fields h
  refine ⟨loss, hl, loss.selected.property.2.2.2.2.1, loss.payload_read,
    (EmpiricalV2.Observation.atSite_eq_some _ _ _).mp loss.train_read, ?_,
    loss.data.property.2.1.2.2.2, fun j => ⟨(loss.data.property.2.1.1 j).1, ?_⟩⟩
  · rw [hb]
    simp only [LossArithmetic.batches, EmpiricalV2.LossResult.consumedInputs, List.map_ofFn,
      Function.comp_def]
  · exact EmpiricalV2.readLoss_sound _ _ _ (loss.inputs_read j)

/-- The prediction rows of an imported checkpoint are the `score_topk_indices`
rows of the test pass recorded in the requested capture, one-based class
indices read as zero-based classes, at the positions of the checked index
partition of the evaluation set of the version-2 declaration, whose
identifiers are `EmpiricalV2.evaluationId`. -/
theorem importCheckpoint_rows {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    ∃ counts : EmpiricalV2.CountsResult e request entry,
      EmpiricalV2.projectCounts e request entry = some counts ∧
      c.predictions = counts.predictions ∧
      entry.captures[request.capture]? = some counts.selected.val ∧
      counts.selected.val.payload = some counts.payload ∧
      counts.evaluation.val.exampleId = EmpiricalV2.evaluationId e ∧
      (∀ j : Fin (EmpiricalV2.geometry e .test).jobs,
        counts.payload.test.batches[j.val]? = some (counts.data.val.jobs j) ∧
        (counts.data.val.jobs j).indices = .observed .loader_indices (counts.data.val.indices j) ∧
        (counts.data.val.jobs j).targets = .observed .loader_targets (counts.data.val.targets j) ∧
        (counts.data.val.jobs j).ranks = .observed .score_topk_indices (counts.ranks j)) ∧
      ∃ B : Scoring.BatchPartition e.evaluationSize (EmpiricalV2.geometry e .test).jobs,
        EmpiricalBatches.projectPartition (EmpiricalV2.geometry e .test).jobSize
            counts.data.val.indices = some B ∧
        B.size = (EmpiricalV2.geometry e .test).jobSize ∧
        EmpiricalBatches.IdAgreement B counts.evaluation.val
          (EmpiricalV2.batchIdentifiers counts.data counts.evaluation.val) ∧
        (∀ j (i : Fin (B.size j)),
          nativeRead (counts.data.val.indices j) e.evaluationSize [i.val] = .ok (B.index ⟨j, i⟩) ∧
          nativeRead (counts.data.val.targets j) e.classes [i.val] =
            .ok (counts.evaluation.val.target (B.index ⟨j, i⟩)) ∧
          ∀ t : Fin 5, nativeRead (counts.ranks j) e.classes [i.val, t.val] =
            .ok (c.predictions.rank (B.index ⟨j, i⟩) t)) := by
  obtain ⟨counts, _, hc, _, hp, _, _, _, _⟩ := importCheckpoint_fields h
  rw [hp]
  exact ⟨counts, hc, rfl, counts.selected.property.2.2.2.2.1, counts.payload_read,
    counts.evaluation.property.2.2.1,
    fun j => ⟨(counts.data.property.2.1.1 j).1, (counts.data.property.2.1.1 j).2.2.1,
      (counts.data.property.2.1.1 j).2.2.2,
      (EmpiricalV2.Observation.atSite_eq_some _ _ _).mp (counts.ranks_read j)⟩,
    EmpiricalV2.projectCounts_original_rows e request entry counts hc⟩

/-- The classification counts and the exact mean loss that the production
projections report for the requested capture are computed from the imported
checkpoint: the counts of its predictions on the projected evaluation set, and
the mean of its batch records, whose sizes sum to the declared training size. -/
theorem importCheckpoint_counts_loss {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    ∃ (counts : EmpiricalV2.CountsResult e request entry)
      (loss : EmpiricalV2.LossResult e request entry),
      EmpiricalV2.projectCounts e request entry = some counts ∧
      EmpiricalV2.projectLoss e request entry = some loss ∧
      counts.counts = checkedCounts counts.evaluation.val c.predictions ∧
      MatchedLoss.meanLoss c.batches = some loss.mean ∧
      MatchedLoss.totalExamples c.batches = e.trainingSize := by
  obtain ⟨counts, loss, hc, hl, hp, hb, _, _, _⟩ := importCheckpoint_fields h
  refine ⟨counts, loss, hc, hl, (congrArg (checkedCounts counts.evaluation.val) hp).symm, ?_, ?_⟩
  · rw [hb]
    exact (EmpiricalV2.projectLoss_mean e request entry loss hl).1
  · rw [hb, LossArithmetic.batches_total]
    exact (EmpiricalV2.projectLoss_sizes_total e request entry loss hl).2

private theorem none_of_forall {α : Type*} {o : Option α} (h : ∀ a, o = some a → False) :
    o = none := by
  cases o with
  | none => rfl
  | some a => exact (h a rfl).elim

/-- An entry under another key gives no checkpoint. -/
theorem importCheckpoint_none_of_key {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} (h : entry.key ≠ request.key) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  exact h (importCheckpoint_records hi).1

/-- A request whose capture position holds no capture gives no checkpoint. -/
theorem importCheckpoint_none_of_absent {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} (h : entry.captures[request.capture]? = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture, _, _, hc, _⟩ := importCheckpoint_records hi
  rw [h] at hc
  cases hc

/-- A requested capture without payload gives no checkpoint. -/
theorem importCheckpoint_none_of_payload {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture}
    (hc : entry.captures[request.capture]? = some capture) (h : capture.payload = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload, _, hc', hp, _⟩ := importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [h] at hp
  cases hp

/-- A failed capture (evaluation error) gives no checkpoint. -/
theorem importCheckpoint_none_of_failed {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture}
    (hc : entry.captures[request.capture]? = some capture) (h : capture.evaluationError = true) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', _, _, hc', _, _, _, _, _, _, _, herr⟩ := importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [h] at herr
  cases herr

/-- A capture that did not return (a started capture of status `partial`, or a
capture that never started) gives no checkpoint. -/
theorem importCheckpoint_none_of_partial {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture}
    (hc : entry.captures[request.capture]? = some capture) (h : capture.returned = false) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', _, _, hc', _, _, _, _, _, _, hret, _⟩ := importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [h] at hret
  cases hret

/-- A payload that records no training pass at `pass_return` gives no
checkpoint. -/
theorem importCheckpoint_none_of_train {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture} {payload : EmpiricalV2.Payload}
    (hc : entry.captures[request.capture]? = some capture) (hp : capture.payload = some payload)
    (h : payload.train.atSite .pass_return = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload', train, hc', hp', ht, _⟩ := importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mpr ht] at h
  cases h

/-- A training pass without an epoch word at `pass_call` gives no checkpoint. -/
theorem importCheckpoint_none_of_trainEpoch {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture} {payload : EmpiricalV2.Payload}
    {train : EmpiricalV2.Pass} (hc : entry.captures[request.capture]? = some capture)
    (hp : capture.payload = some payload) (ht : payload.train = .observed .pass_return train)
    (h : train.epoch.atSite .pass_call = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload', train', hc', hp', ht', ⟨word, hw, _⟩, _⟩ :=
    importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  rw [ht] at ht'
  cases ht'
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mpr hw] at h
  cases h

/-- A test pass without an epoch word at `pass_call` gives no checkpoint. -/
theorem importCheckpoint_none_of_testEpoch {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture} {payload : EmpiricalV2.Payload}
    (hc : entry.captures[request.capture]? = some capture) (hp : capture.payload = some payload)
    (h : payload.test.epoch.atSite .pass_call = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload', _, hc', hp', _, _, ⟨word, hw, _⟩, _⟩ :=
    importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mpr hw] at h
  cases h

/-- A training batch without a word at `criterion_return` gives no checkpoint. -/
theorem importCheckpoint_none_of_lossWord {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture} {payload : EmpiricalV2.Payload}
    {train : EmpiricalV2.Pass} {batch : EmpiricalV2.Batch}
    (hc : entry.captures[request.capture]? = some capture) (hp : capture.payload = some payload)
    (ht : payload.train = .observed .pass_return train) (hb : batch ∈ train.batches)
    (h : batch.loss.atSite .criterion_return = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload', train', hc', hp', ht', _, _, hlosses, _⟩ :=
    importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  rw [ht] at ht'
  cases ht'
  obtain ⟨word, hw, _⟩ := hlosses batch hb
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mpr hw] at h
  cases h

/-- A test batch without a rank tensor at `score_topk_indices` gives no
checkpoint. -/
theorem importCheckpoint_none_of_rankTensor {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {capture : EmpiricalV2.Capture} {payload : EmpiricalV2.Payload}
    {batch : EmpiricalV2.Batch} (hc : entry.captures[request.capture]? = some capture)
    (hp : capture.payload = some payload) (hb : batch ∈ payload.test.batches)
    (h : batch.ranks.atSite .score_topk_indices = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, _, _, _, capture', payload', _, hc', hp', _, _, _, _, hranks, _⟩ :=
    importCheckpoint_records hi
  rw [hc] at hc'
  cases hc'
  rw [hp] at hp'
  cases hp'
  obtain ⟨t, ht⟩ := hranks batch hb
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mpr ht] at h
  cases h

/-- A capture that the count projection rejects gives no checkpoint. -/
theorem importCheckpoint_none_of_counts {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} (h : EmpiricalV2.projectCounts e request entry = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨counts, _, hc, _⟩ := importCheckpoint_fields hi
  rw [h] at hc
  cases hc

/-- A capture that the loss projection rejects gives no checkpoint. -/
theorem importCheckpoint_none_of_loss {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} (h : EmpiricalV2.projectLoss e request entry = none) :
    importCheckpoint e request entry = none := by
  refine none_of_forall fun x hi => ?_
  obtain ⟨k, c⟩ := x
  obtain ⟨_, loss, _, hl, _⟩ := importCheckpoint_fields hi
  rw [h] at hl
  cases hl

/-! ## One run -/

/-- The captures that one run of one Observed document selects: the document
identifier, the segment contexts of the run, the one segment index of the
selected captures, the version-2 run key (experiment and seed identifiers,
zero-based rate and decay indices) and, for the checkpoint indices `0, 1, ...`
in order, the selected capture position and the supplied entry. -/
structure RunCaptures where
  document : String
  segments : List String
  segment : ℕ
  experiment : String
  seed : String
  rate : ℕ
  decay : ℕ
  captures : List (ℕ × EmpiricalV2.Entry)

/-- The request for checkpoint index `i` at capture position `capture`. -/
def RunCaptures.request (run : RunCaptures) (i capture : ℕ) : EmpiricalV2.At :=
  ⟨⟨run.experiment, run.seed, run.rate, run.decay, i⟩, capture⟩

/-- An entry and a selected capture position belong to the run: the entry is
one of the run's Observed document, with the run's segment contexts, and the
selected capture lies in the run's segment. -/
def RunCaptures.Belongs (run : RunCaptures) (capture : ℕ) (entry : EmpiricalV2.Entry) : Prop :=
  entry.documentId = run.document ∧ entry.segmentContexts = run.segments ∧
    (entry.captures[capture]?.bind EmpiricalV2.Capture.segment) = some run.segment

instance (run : RunCaptures) (capture : ℕ) (entry : EmpiricalV2.Entry) :
    Decidable (run.Belongs capture entry) := by
  unfold RunCaptures.Belongs
  infer_instance

/-- The imported checkpoints of the captures from checkpoint index `i` on. -/
def importFrom (e : EmpiricalV2.Expected) (run : RunCaptures) :
    ℕ → List (ℕ × EmpiricalV2.Entry) →
      Option (List (ℕ × CheckpointObservation e.evaluationSize e.classes))
  | _, [] => some []
  | i, (capture, entry) :: rest =>
      if run.Belongs capture entry then
        match importCheckpoint e (run.request i capture) entry, importFrom e run (i + 1) rest with
        | some c, some cs => some (c :: cs)
        | _, _ => none
      else none

/-- The imported observation of one run: the run's experiment is the declared
one, its capture list is not empty, and every capture belongs to the run and
imports. -/
def importRun (e : EmpiricalV2.Expected) (run : RunCaptures) :
    Option (Observation e.evaluationSize e.classes) :=
  if run.experiment = e.experiment ∧ run.captures ≠ [] then
    (importFrom e run 0 run.captures).map Observation.mk
  else none

theorem importFrom_spec (e : EmpiricalV2.Expected) (run : RunCaptures) :
    ∀ (i : ℕ) (cs : List (ℕ × EmpiricalV2.Entry))
      (out : List (ℕ × CheckpointObservation e.evaluationSize e.classes)),
      importFrom e run i cs = some out →
      out.length = cs.length ∧ ∀ (j : ℕ) (hj : j < cs.length),
        run.Belongs cs[j].1 cs[j].2 ∧
          importCheckpoint e (run.request (i + j) cs[j].1) cs[j].2 = out[j]?
  | i, [], out, h => by
      simp only [importFrom, Option.some.injEq] at h
      subst h
      exact ⟨rfl, fun j hj => by simp at hj⟩
  | i, (capture, entry) :: rest, out, h => by
      simp only [importFrom] at h
      by_cases hb : run.Belongs capture entry
      · rw [ite_eq_left hb] at h
        cases hc : importCheckpoint e (run.request i capture) entry with
        | none => simp [hc] at h
        | some c =>
            cases hr : importFrom e run (i + 1) rest with
            | none => simp [hc, hr] at h
            | some cs =>
                simp only [hc, hr, Option.some.injEq] at h
                subst h
                obtain ⟨hlen, hall⟩ := importFrom_spec e run (i + 1) rest cs hr
                refine ⟨by simp [hlen], fun j hj => ?_⟩
                cases j with
                | zero => exact ⟨hb, by simpa using hc⟩
                | succ j =>
                    have hj' : j < rest.length := by simpa using hj
                    obtain ⟨hbj, hs⟩ := hall j hj'
                    rw [show i + 1 + j = i + (j + 1) by omega] at hs
                    exact ⟨by simpa using hbj, by simpa using hs⟩
      · rw [ite_eq_right hb] at h
        cases h

/-- The checkpoints of an imported run are, in order, the imported checkpoints
of the captures that the run selects for the checkpoint indices `0, 1, ...`;
the run's experiment is the declared one, its capture list is not empty, and
every selected capture belongs to the run. -/
theorem importRun_checkpoints {e : EmpiricalV2.Expected} {run : RunCaptures}
    {obs : Observation e.evaluationSize e.classes} (h : importRun e run = some obs) :
    run.experiment = e.experiment ∧ run.captures ≠ [] ∧
      obs.checkpoints.length = run.captures.length ∧
      ∀ (j : ℕ) (hj : j < run.captures.length),
        run.Belongs run.captures[j].1 run.captures[j].2 ∧
          importCheckpoint e (run.request j run.captures[j].1) run.captures[j].2 =
            obs.checkpoints[j]? := by
  unfold importRun at h
  by_cases hx : run.experiment = e.experiment ∧ run.captures ≠ []
  · rw [ite_eq_left hx] at h
    obtain ⟨out, hout, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hl, hall⟩ := importFrom_spec e run 0 run.captures out hout
    refine ⟨hx.1, hx.2, hl, fun j hj => ?_⟩
    obtain ⟨hb, hs⟩ := hall j hj
    exact ⟨hb, by simpa using hs⟩
  · rw [ite_eq_right hx] at h
    cases h

/-- A run with one rejected capture gives no observation. -/
theorem importRun_none_of_rejected {e : EmpiricalV2.Expected} {run : RunCaptures} {j : ℕ}
    (hj : j < run.captures.length)
    (h : importCheckpoint e (run.request j run.captures[j].1) run.captures[j].2 = none) :
    importRun e run = none := by
  refine none_of_forall fun obs hr => ?_
  obtain ⟨_, _, hl, hall⟩ := importRun_checkpoints hr
  have hj' : j < obs.checkpoints.length := by omega
  have hs := (hall j hj).2
  rw [h, List.getElem?_eq_getElem hj'] at hs
  cases hs

/-- A run with one entry or capture that does not belong to it gives no
observation. -/
theorem importRun_none_of_foreign {e : EmpiricalV2.Expected} {run : RunCaptures} {j : ℕ}
    (hj : j < run.captures.length) (h : ¬ run.Belongs run.captures[j].1 run.captures[j].2) :
    importRun e run = none :=
  none_of_forall fun _ hr => h ((importRun_checkpoints hr).2.2.2 j hj).1

/-- An entry of another Observed document gives no observation. -/
theorem importRun_none_of_document {e : EmpiricalV2.Expected} {run : RunCaptures} {j : ℕ}
    (hj : j < run.captures.length) (h : run.captures[j].2.documentId ≠ run.document) :
    importRun e run = none :=
  importRun_none_of_foreign hj fun hb => h hb.1

/-- An entry with other segment contexts gives no observation. -/
theorem importRun_none_of_contexts {e : EmpiricalV2.Expected} {run : RunCaptures} {j : ℕ}
    (hj : j < run.captures.length) (h : run.captures[j].2.segmentContexts ≠ run.segments) :
    importRun e run = none :=
  importRun_none_of_foreign hj fun hb => h hb.2.1

/-- A selected capture outside the run's segment gives no observation. -/
theorem importRun_none_of_segment {e : EmpiricalV2.Expected} {run : RunCaptures} {j : ℕ}
    (hj : j < run.captures.length)
    (h : (run.captures[j].2.captures[run.captures[j].1]?.bind EmpiricalV2.Capture.segment) ≠
      some run.segment) :
    importRun e run = none :=
  importRun_none_of_foreign hj fun hb => h hb.2.2

/-- Entries of two different Observed documents never form one imported run. -/
theorem importRun_mixed_documents {e : EmpiricalV2.Expected} {run : RunCaptures} {i j : ℕ}
    (hi : i < run.captures.length) (hj : j < run.captures.length)
    (h : run.captures[i].2.documentId ≠ run.captures[j].2.documentId) :
    importRun e run = none := by
  refine none_of_forall fun obs hr => ?_
  obtain ⟨_, _, _, hall⟩ := importRun_checkpoints hr
  exact h (((hall i hi).1.1).trans ((hall j hj).1.1).symm)

/-- Captures of two different segments never form one imported run. -/
theorem importRun_mixed_segments {e : EmpiricalV2.Expected} {run : RunCaptures} {i j : ℕ}
    (hi : i < run.captures.length) (hj : j < run.captures.length)
    (h : (run.captures[i].2.captures[run.captures[i].1]?.bind EmpiricalV2.Capture.segment) ≠
      (run.captures[j].2.captures[run.captures[j].1]?.bind EmpiricalV2.Capture.segment)) :
    importRun e run = none := by
  refine none_of_forall fun obs hr => ?_
  obtain ⟨_, _, _, hall⟩ := importRun_checkpoints hr
  exact h (((hall i hi).1.2.2).trans ((hall j hj).1.2.2).symm)

/-- A run of another experiment gives no observation. -/
theorem importRun_none_of_experiment {e : EmpiricalV2.Expected} {run : RunCaptures}
    (h : run.experiment ≠ e.experiment) : importRun e run = none :=
  none_of_forall fun _ hr => h (importRun_checkpoints hr).1

/-- A run without captures gives no observation. -/
theorem importRun_none_of_empty {e : EmpiricalV2.Expected} {run : RunCaptures}
    (h : run.captures = []) : importRun e run = none :=
  none_of_forall fun _ hr => (importRun_checkpoints hr).2.1 h

/-- Every entry of an imported run belongs to the run's Observed document and
segment contexts, its selected capture lies in the run's segment, and it
carries the run's key with its checkpoint index under the declared experiment,
Expected reference and purpose. -/
theorem importRun_identity {e : EmpiricalV2.Expected} {run : RunCaptures}
    {obs : Observation e.evaluationSize e.classes} (h : importRun e run = some obs)
    (j : ℕ) (hj : j < run.captures.length) :
    run.captures[j].2.documentId = run.document ∧
      run.captures[j].2.segmentContexts = run.segments ∧
      (run.captures[j].2.captures[run.captures[j].1]?.bind EmpiricalV2.Capture.segment) =
        some run.segment ∧
      run.captures[j].2.key = ⟨run.experiment, run.seed, run.rate, run.decay, j⟩ ∧
      run.experiment = e.experiment ∧ run.captures[j].2.expected = e.document ∧
      run.captures[j].2.purpose = e.purpose := by
  obtain ⟨hx, _, hl, hall⟩ := importRun_checkpoints h
  have hj' : j < obs.checkpoints.length := by omega
  obtain ⟨hb, hs⟩ := hall j hj
  rw [List.getElem?_eq_getElem hj'] at hs
  have hr := importCheckpoint_records (k := obs.checkpoints[j].1) (c := obs.checkpoints[j].2) hs
  exact ⟨hb.1, hb.2.1, hb.2.2, hr.1, hx, hr.2.2.1, hr.2.2.2.1⟩

/-! ## Designation, provenance and run keys -/

/-- Designation parameters of an import: the execution context whose run keys
designate the runs, with the training-set size, test-set size and number of
classes of the version-2 declaration; base options, the nominal grid and its
token/word/value correspondence; and each seed identifier's designated value.
These are expected options, not a decoding of the Observed context's options. -/
structure ImportDesignation (C σ ρ : Type*) (m : ℕ) (e : EmpiricalV2.Expected) (r d : ℕ) where
  context : Context C σ ρ m e.trainingSize e.evaluationSize e.classes
  base : Options
  grid : ParameterGrid r d
  loading : GridLoading grid
  seedOf : String → Option ℕ

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

/-- The agreement of a designation with the version-2 declaration that the
typed records decide: the designated test set has the identifiers
`EmpiricalV2.evaluationId` and the declared targets, and the designated batch
size and number of evaluation crops are the declared ones. Loaded rate and
decay values must be distinct within their axes for key-based assembly, and
every coordinate token must pass the strict correct-rounding check. -/
def ImportDesignation.Agrees (des : ImportDesignation C σ ρ m e r d) : Prop :=
  EmpiricalV2.EvaluationChecks e des.context.input.evaluation ∧
    des.base.batchSize = e.trainingBatchSize ∧ des.base.batchSize = e.conditionBatchSize ∧
    e.evaluationCrops = (if des.base.tenCrop then 10 else 1) ∧
    des.loading.Separated ∧ des.loading.StrictlyChecked

instance ImportDesignation.decidableAgrees (des : ImportDesignation C σ ρ m e r d) :
    Decidable des.Agrees := by
  unfold ImportDesignation.Agrees
  infer_instance

/-- The designated options of a grid cell with a seed value. -/
def ImportDesignation.options (des : ImportDesignation C σ ρ m e r d)
    (cell : Fin r × Fin d) (seed : ℕ) : Options :=
  { des.loading.options des.base cell with seed := seed }

/-- Designated options contain the loaded finite values of the cell and the
given seed. Nominal coordinates remain in the grid, not in runtime options. -/
theorem ImportDesignation.options_fields (des : ImportDesignation C σ ρ m e r d)
    (cell : Fin r × Fin d) (seed : ℕ) :
    des.options cell seed =
      { des.base with learningRate := (des.loading.rate cell.1).value,
                      weightDecay := (des.loading.decay cell.2).value, seed := seed } :=
  rfl

/-- An imported run with its provenance: the keyed observation, the Observed
document identifier, the reference of the Expected document, the segment index
and the capture position of every checkpoint index. -/
structure ImportedRun (n classes : ℕ) where
  keyed : KeyedObservation n classes
  document : String
  expected : EmpiricalV2.Ref
  segment : ℕ
  positions : List ℕ

/-- The imported run with the run key that the designation gives to its cell
and seed value, for a designation that agrees with the declaration and a run
with one checkpoint per configured epoch. The label names the version-2
experiment and seed identifiers; lookup and assembly never consult it. -/
def importKeyed (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (run : RunCaptures) : Option (ImportedRun e.evaluationSize e.classes) :=
  if des.Agrees then
    if ha : run.rate < r then
      if hb : run.decay < d then
        match des.seedOf run.seed, importRun e run with
        | some s, some obs =>
            if obs.checkpoints.length =
                (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s).epochCount then
              some ⟨⟨run.experiment ++ " " ++ run.seed,
                  des.context.key (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s), obs⟩,
                run.document, e.document, run.segment, run.captures.map Prod.fst⟩
            else none
        | _, _ => none
      else none
    else none
  else none

/-- An imported run carries the imported observation of the run, the version-2
identifiers as label, the designated key of the cell given by the run's rate
and decay indices and of the seed value of its seed identifier, and the run's
provenance; the designation agrees with the declaration, and there is one
checkpoint per configured epoch. -/
theorem importKeyed_fields {des : ImportDesignation C σ ρ m e r d} {run : RunCaptures}
    {x : ImportedRun e.evaluationSize e.classes} (h : importKeyed e des run = some x) :
    ∃ (ha : run.rate < r) (hb : run.decay < d) (s : ℕ), des.seedOf run.seed = some s ∧
      importRun e run = some x.keyed.observation ∧
      x.keyed.label = run.experiment ++ " " ++ run.seed ∧
      x.keyed.key = des.context.key (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s) ∧
      x.document = run.document ∧ x.expected = e.document ∧ x.segment = run.segment ∧
      x.positions = run.captures.map Prod.fst ∧ des.Agrees ∧
      x.keyed.observation.checkpoints.length =
        (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s).epochCount := by
  unfold importKeyed at h
  by_cases hag : des.Agrees
  · rw [ite_eq_left hag] at h
    by_cases ha : run.rate < r
    · by_cases hb : run.decay < d
      · rw [dite_eq_left ha, dite_eq_left hb] at h
        cases hs : des.seedOf run.seed with
        | none => simp [hs] at h
        | some s =>
            cases hr : importRun e run with
            | none => simp [hs, hr] at h
            | some obs =>
                simp only [hs, hr] at h
                by_cases hlen : obs.checkpoints.length =
                    (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s).epochCount
                · rw [ite_eq_left hlen] at h
                  cases h
                  exact ⟨ha, hb, s, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hag, hlen⟩
                · rw [ite_eq_right hlen] at h
                  cases h
      · rw [dite_eq_left ha, dite_eq_right hb] at h
        cases h
    · rw [dite_eq_right ha] at h
      cases h
  · rw [ite_eq_right hag] at h
    cases h

/-- A designation that disagrees with the version-2 declaration imports no
run. -/
theorem importKeyed_none_of_disagreement {des : ImportDesignation C σ ρ m e r d} {run : RunCaptures}
    (h : ¬ des.Agrees) : importKeyed e des run = none :=
  none_of_forall fun _ hx => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hag, _⟩ := importKeyed_fields hx
    exact h hag

/-- A run whose number of checkpoints differs from the configured number of
epochs imports to no run. -/
theorem importKeyed_none_of_length {des : ImportDesignation C σ ρ m e r d} {run : RunCaptures}
    (h : ∀ (ha : run.rate < r) (hb : run.decay < d) (s : ℕ),
      run.captures.length ≠ (des.options (⟨run.rate, ha⟩, ⟨run.decay, hb⟩) s).epochCount) :
    importKeyed e des run = none :=
  none_of_forall fun _ hx => by
    obtain ⟨ha, hb, s, _, hr, _, _, _, _, _, _, _, hlen⟩ := importKeyed_fields hx
    obtain ⟨_, _, hl, _⟩ := importRun_checkpoints hr
    exact h ha hb s (hl.symm.trans hlen)

/-- The run key of an imported run determines its rate and decay indices and
the seed value of its seed identifier: two imported runs under one key share
their grid cell and seed value. -/
theorem importKeyed_key_eq {des : ImportDesignation C σ ρ m e r d} {run run' : RunCaptures}
    {x x' : ImportedRun e.evaluationSize e.classes} (h : importKeyed e des run = some x)
    (h' : importKeyed e des run' = some x') (hk : x.keyed.key = x'.keyed.key) :
    run.rate = run'.rate ∧ run.decay = run'.decay ∧ des.seedOf run.seed = des.seedOf run'.seed := by
  obtain ⟨ha, hb, s, hs, _, _, hkey, _, _, _, _, hag, _⟩ := importKeyed_fields h
  obtain ⟨ha', hb', s', hs', _, _, hkey', _⟩ := importKeyed_fields h'
  have ho := congrArg RunKey.options (hkey.symm.trans (hk.trans hkey'))
  have hr : (des.loading.rate ⟨run.rate, ha⟩).value =
      (des.loading.rate ⟨run'.rate, ha'⟩).value :=
    congrArg Options.learningRate ho
  have hd : (des.loading.decay ⟨run.decay, hb⟩).value =
      (des.loading.decay ⟨run'.decay, hb'⟩).value :=
    congrArg Options.weightDecay ho
  have hseed : s = s' := congrArg Options.seed ho
  have separated := hag.2.2.2.2.1
  refine ⟨congrArg Fin.val (separated.1 hr),
    congrArg Fin.val (separated.2 hd), ?_⟩
  rw [hs, hs', hseed]

/-- The evaluation set of a version-2 declaration is determined by
`EmpiricalV2.EvaluationChecks`. -/
theorem evaluationChecks_unique {s s' : EvaluationSet e.evaluationSize e.classes}
    (hs : EmpiricalV2.EvaluationChecks e s) (hs' : EmpiricalV2.EvaluationChecks e s') : s = s' := by
  have hid := hs.2.2.1
  have hid' := hs'.2.2.1
  have htarget : s.target = s'.target := by
    funext i
    have h₂ := hs'.2.2.2 i
    rw [hs.2.2.2 i] at h₂
    exact Fin.ext (by have := Option.some.inj h₂; omega)
  cases s
  cases s'
  simp only at hid hid' htarget
  subst hid hid' htarget
  rfl

/-- On the designated test set, the classification counts of every imported
checkpoint are those that the count projection reports for its capture. -/
theorem importKeyed_counts {des : ImportDesignation C σ ρ m e r d} {run : RunCaptures}
    {x : ImportedRun e.evaluationSize e.classes} (h : importKeyed e des run = some x)
    {j k : ℕ} {c : CheckpointObservation e.evaluationSize e.classes}
    (hj : j < run.captures.length) (hc : x.keyed.observation.checkpoints[j]? = some (k, c)) :
    ∃ counts : EmpiricalV2.CountsResult e (run.request j run.captures[j].1) run.captures[j].2,
      EmpiricalV2.projectCounts e (run.request j run.captures[j].1) run.captures[j].2 =
        some counts ∧
      checkedCounts des.context.input.evaluation c.predictions = counts.counts := by
  obtain ⟨_, _, _, _, hr, _, _, _, _, _, _, hag, _⟩ := importKeyed_fields h
  obtain ⟨_, _, _, hall⟩ := importRun_checkpoints hr
  have hi := (hall j hj).2
  rw [hc] at hi
  obtain ⟨counts, _, hcounts, _, hcc, _⟩ := importCheckpoint_counts_loss hi
  refine ⟨counts, hcounts, ?_⟩
  rw [hcc, evaluationChecks_unique hag.1 counts.evaluation.property]

/-- The imported runs of one Observed document under one declaration and one
designation; none unless every run names that document and imports. -/
def importGrid (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (document : String) : List RunCaptures → Option (List (ImportedRun e.evaluationSize e.classes))
  | [] => some []
  | run :: rest =>
      if run.document = document then
        match importKeyed e des run, importGrid e des document rest with
        | some x, some xs => some (x :: xs)
        | _, _ => none
      else none

/-- Every run imported by `importGrid` is the import of a supplied run of the
document, under the declaration's Expected reference. -/
theorem importGrid_provenance {des : ImportDesignation C σ ρ m e r d} {document : String} :
    ∀ (runs : List RunCaptures) (xs : List (ImportedRun e.evaluationSize e.classes)),
      importGrid e des document runs = some xs →
      ∀ x ∈ xs, x.document = document ∧ x.expected = e.document ∧
        ∃ run ∈ runs, importKeyed e des run = some x
  | [], xs, h => by
      simp only [importGrid, Option.some.injEq] at h
      subst h
      simp
  | run :: rest, xs, h => by
      simp only [importGrid] at h
      by_cases hd : run.document = document
      · rw [ite_eq_left hd] at h
        cases hx : importKeyed e des run with
        | none => simp [hx] at h
        | some y =>
            cases hr : importGrid e des document rest with
            | none => simp [hx, hr] at h
            | some ys =>
                simp only [hx, hr, Option.some.injEq] at h
                subst h
                intro x hmem
                rcases List.mem_cons.mp hmem with rfl | hmem
                · obtain ⟨_, _, _, _, _, _, _, hdoc, hexp, _⟩ := importKeyed_fields hx
                  exact ⟨hdoc.trans hd, hexp, run, List.mem_cons_self, hx⟩
                · obtain ⟨h1, h2, run', hrun', hx'⟩ := importGrid_provenance rest ys hr x hmem
                  exact ⟨h1, h2, run', List.mem_cons_of_mem _ hrun', hx'⟩
      · rw [ite_eq_right hd] at h
        cases h

/-- A grid assembled from the runs that `importGrid` imports comes from one
Observed document and one declaration: the observation of every index is the
observation of an imported run of that document under the designated key. -/
theorem importGrid_assembled {ι : Type*} [Fintype ι] {des : ImportDesignation C σ ρ m e r d}
    {document : String} {runs : List RunCaptures} {xs : List (ImportedRun e.evaluationSize e.classes)}
    (h : importGrid e des document runs = some xs) {designated : ι → RunKey}
    {f : ι → Observation e.evaluationSize e.classes}
    (ha : assemble designated (xs.map ImportedRun.keyed) = some f) (i : ι) :
    ∃ x ∈ xs, x.keyed.key = designated i ∧ x.keyed.observation = f i ∧
      x.document = document ∧ x.expected = e.document ∧
      ∃ run ∈ runs, importKeyed e des run = some x := by
  obtain ⟨y, hy, hkey, hobs⟩ := assemble_sound ha i
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  obtain ⟨hdoc, hexp, hrun⟩ := importGrid_provenance runs xs h x hx
  exact ⟨x, hx, hkey, hobs, hdoc, hexp, hrun⟩

end AdamW.Execution
