import AdamW.ExecutionImport

/-!
# Prediction import without a training-loss requirement

Classification quantities consume the test predictions, not the training loss.
`importRanks` checks the existing count projection, return without an evaluation error and the
test epoch. It neither reads nor invents training-loss records. The combined
import `importCheckpoint` retains its stronger domain for quantities that also
consume loss. On that domain the two imports return identical predictions.

`assessRankRun` retains one result, including failures, for every supplied
checkpoint of a run. It checks document/segment membership and the expected
epoch sequence. No failed checkpoint is filtered out. `rankEntry` supplies the
existing prediction-record interface without manufacturing a loss value.
The test epoch must be observed and a finite natural number. This is a stronger
domain than the version-2 count projection alone. `rankEntry`'s status describes
eligibility for this classification quantity, not the status of the original
capture, which remains unchanged. `rankRecordsOf` checks the evaluation-set
association, but its grid indexing remains caller-supplied; it does not itself
run `assessRankRun`, require a nonempty run, or detect a truncated supplied list.
These checks do not authenticate execution, check option correspondence, or
establish a fresh/resumed-run relation.
-/

namespace AdamW.Execution

open ExperimentComparisons ExperimentDesign

inductive RankImportError where
  /-- The existing count projection rejected the record: absent data, invalid
  data and a mismatched request all produce this result. -/
  | countsUnavailable
  | incompleteCapture
  | invalidEpoch
  | foreignCapture
  | wrongExperiment
  | unexpectedEpoch (expected observed : ℕ)
  | wrongRunIdentity
  | checkpointCount (expected observed : ℕ)
  | missingRun
  | missingCheckpoint
  | unexpectedBudget (expected : ℚ) (observed : ℕ)
  deriving DecidableEq, Repr

abbrev RankImportResult (n classes : ℕ) :=
  Except RankImportError (ℕ × RankedPredictions n classes)

/-- Inspect a rejection without requiring decidable equality of prediction
functions. This operation preserves the exact error, not only failure status. -/
def rankImportError? {n classes : ℕ} : RankImportResult n classes → Option RankImportError
  | .error error => some error
  | .ok _ => none

theorem rankImportError?_eq_some_iff {n classes : ℕ}
    (result : RankImportResult n classes) (error : RankImportError) :
    rankImportError? result = some error ↔ result = .error error := by
  cases result <;> simp [rankImportError?]

/-- Eligibility for classification-only quantities. Rejected records retain
an error result; no training-loss record is required or synthesized. -/
def importRanks (e : EmpiricalV2.Expected) (request : EmpiricalV2.At)
    (entry : EmpiricalV2.Entry) : RankImportResult e.evaluationSize e.classes :=
  match EmpiricalV2.projectCounts e request entry with
  | none => .error .countsUnavailable
  | some counts =>
      if CaptureComplete counts.selected.val then
        match readEpoch counts.payload.test.epoch with
        | none => .error .invalidEpoch
        | some epoch => .ok (epoch, counts.predictions)
      else .error .incompleteCapture

/-- Exact successful-import domain and the preserved quantities. -/
theorem importRanks_iff {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {p : RankedPredictions e.evaluationSize e.classes} :
    importRanks e request entry = .ok (k, p) ↔
      ∃ counts : EmpiricalV2.CountsResult e request entry,
        EmpiricalV2.projectCounts e request entry = some counts ∧
        CaptureComplete counts.selected.val ∧
        readEpoch counts.payload.test.epoch = some k ∧ p = counts.predictions := by
  constructor
  · intro h
    unfold importRanks at h
    cases hc : EmpiricalV2.projectCounts e request entry with
    | none => simp [hc] at h
    | some counts =>
        simp only [hc] at h
        by_cases hs : CaptureComplete counts.selected.val
        · rw [ite_eq_left hs] at h
          cases he : readEpoch counts.payload.test.epoch with
          | none => simp [he] at h
          | some epoch =>
              simp only [he] at h
              cases h
              exact ⟨counts, rfl, hs, he, rfl⟩
        · rw [ite_eq_right hs] at h
          cases h
  · rintro ⟨counts, hc, hs, he, rfl⟩
    simp [importRanks, hc, hs, he]

/-- The count projection computes exactly the counts of the imported ranks,
on its checked evaluation set. -/
theorem importRanks_counts {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {p : RankedPredictions e.evaluationSize e.classes}
    (h : importRanks e request entry = .ok (k, p)) :
    ∃ counts : EmpiricalV2.CountsResult e request entry,
      EmpiricalV2.projectCounts e request entry = some counts ∧
      counts.counts = checkedCounts counts.evaluation.val p := by
  obtain ⟨counts, hc, _, _, rfl⟩ := importRanks_iff.mp h
  exact ⟨counts, hc, rfl⟩

/-- Counts on the designated evaluation set agree with the count projection,
provided the identifiers and targets pass the same declaration check. -/
theorem importRanks_counts_on {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {p : RankedPredictions e.evaluationSize e.classes}
    {s : EvaluationSet e.evaluationSize e.classes} (hs : EmpiricalV2.EvaluationChecks e s)
    (h : importRanks e request entry = .ok (k, p)) :
    ∃ counts : EmpiricalV2.CountsResult e request entry,
      EmpiricalV2.projectCounts e request entry = some counts ∧
      checkedCounts s p = counts.counts := by
  obtain ⟨counts, hc, hp⟩ := importRanks_counts h
  exact ⟨counts, hc, by rw [hp, evaluationChecks_unique hs counts.evaluation.property]⟩

/-- A successful combined import agrees with the classification-only import.
The converse need not hold when training losses are absent or invalid. -/
theorem importCheckpoint_implies_ranks {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ}
    {c : MatchedLoss.CheckpointObservation e.evaluationSize e.classes}
    (h : importCheckpoint e request entry = some (k, c)) :
    importRanks e request entry = .ok (k, c.predictions) := by
  obtain ⟨counts, _, hc, _, hp, _, _, he, hs⟩ := importCheckpoint_fields h
  exact importRanks_iff.mpr ⟨counts, hc, hs, he, hp⟩

/-- A rank result belongs to the requested key and Expected reference. Its
epoch is the finite natural value of the recorded test-pass binary64 word. -/
theorem importRanks_identity {e : EmpiricalV2.Expected} {request : EmpiricalV2.At}
    {entry : EmpiricalV2.Entry} {k : ℕ} {p : RankedPredictions e.evaluationSize e.classes}
    (h : importRanks e request entry = .ok (k, p)) :
    entry.key = request.key ∧ request.key.experiment = e.experiment ∧
      entry.expected = e.document ∧ entry.purpose = e.purpose ∧
      ∃ (capture : EmpiricalV2.Capture) (payload : EmpiricalV2.Payload)
        (word : EmpiricalV2.Scalar),
        entry.captures[request.capture]? = some capture ∧ capture.payload = some payload ∧
        payload.test.epoch = .observed .pass_call word ∧
        BinaryFloat.toRat word = some (k : ℚ) ∧ CaptureComplete capture := by
  obtain ⟨counts, _, hs, he, _⟩ := importRanks_iff.mp h
  obtain ⟨word, hw, hv⟩ := readEpoch_sound he
  exact ⟨counts.selected.property.2.2.1, counts.selected.property.2.2.2.1,
    counts.selected.property.1, counts.selected.property.2.1,
    counts.selected.val, counts.payload, word, counts.selected.property.2.2.2.2.1,
    counts.payload_read, hw, hv, hs⟩

/-- Retain a classification result only at the designated chronological epoch. -/
def checkRankEpoch {n classes : ℕ} (expected : ℕ) :
    RankImportResult n classes → RankImportResult n classes
  | .error error => .error error
  | .ok (observed, p) =>
      if expected = observed then .ok (observed, p)
      else .error (.unexpectedEpoch expected observed)

theorem checkRankEpoch_ok {n classes expected observed : ℕ}
    {p : RankedPredictions n classes} {result : RankImportResult n classes} :
    checkRankEpoch expected result = .ok (observed, p) ↔
      expected = observed ∧ result = .ok (observed, p) := by
  cases result with
  | error error => simp [checkRankEpoch]
  | ok value =>
      rcases value with ⟨epoch, ranks⟩
      by_cases h : expected = epoch <;> simp [checkRankEpoch, h] <;> grind

/-- Assess every supplied checkpoint in place. This is a map, not a filter;
an unsuccessful checkpoint retains its index and its error. -/
def assessRankRun (e : EmpiricalV2.Expected) (run : RunCaptures) (firstEpoch : ℕ) :
    List (RankImportResult e.evaluationSize e.classes) :=
  run.captures.mapIdx fun i item =>
    if run.experiment ≠ e.experiment then .error .wrongExperiment
    else if run.Belongs item.1 item.2 then
      checkRankEpoch (firstEpoch + i) (importRanks e (run.request i item.1) item.2)
    else .error .foreignCapture

theorem assessRankRun_length (e : EmpiricalV2.Expected) (run : RunCaptures) (firstEpoch : ℕ) :
    (assessRankRun e run firstEpoch).length = run.captures.length := by
  simp [assessRankRun]

/-- Every successful position is the requested capture at that same position,
from the designated document and segment, with the prescribed epoch. -/
theorem assessRankRun_at {e : EmpiricalV2.Expected} {run : RunCaptures}
    {firstEpoch j k : ℕ} {p : RankedPredictions e.evaluationSize e.classes}
    (hj : j < run.captures.length)
    (h : (assessRankRun e run firstEpoch)[j]? = some (.ok (k, p))) :
    run.experiment = e.experiment ∧ run.Belongs run.captures[j].1 run.captures[j].2 ∧
      k = firstEpoch + j ∧
      importRanks e (run.request j run.captures[j].1) run.captures[j].2 = .ok (k, p) := by
  simp only [assessRankRun, List.getElem?_mapIdx, List.getElem?_eq_getElem hj,
    Option.map_some, Option.some.injEq] at h
  by_cases hx : run.experiment ≠ e.experiment
  · simp [hx] at h
  · rw [if_neg hx] at h
    by_cases hb : run.Belongs run.captures[j].1 run.captures[j].2
    · rw [if_pos hb] at h
      obtain ⟨he, hi⟩ := checkRankEpoch_ok.mp h
      exact ⟨not_ne_iff.mp hx, hb, he.symm, hi⟩
    · simp [hb] at h

/-- Classification-entry conversion preserves rejection. An error is not a
complete record, even though other quantities from the capture may be valid. -/
def rankEntry {n classes : ℕ} : RankImportResult n classes → ResultEntry (RankedPredictions n classes)
  | .ok (_, p) => ⟨.complete, some p⟩
  | .error _ => ⟨.failed, none⟩

theorem rankEntry_error {n classes : ℕ} (error : RankImportError) :
    (rankEntry (.error error : RankImportResult n classes)).status = .failed ∧
      (rankEntry (.error error : RankImportResult n classes)).payload = none := ⟨rfl, rfl⟩

/-- A rejected index excludes the existing supplied-measurement premise; it
cannot disappear from the denominator or be replaced by a default prediction. -/
theorem rankEntry_error_not_supplies {ι : Type*} {n classes : ℕ}
    (results : ι → RankImportResult n classes) (i : ι) (error : RankImportError)
    (h : results i = .error error) (measure : ι → RankedPredictions n classes) :
    ¬ RecordPremise.SuppliesMeasurements (fun j => rankEntry (results j)) measure := by
  apply RecordPremise.not_supplies_of_missing i
  simp [h, rankEntry]

/-- The existing finite-experiment interface receives every caller-indexed
result, including failures. The evaluation set passes the declaration check;
method, configuration and grid associations need separate checked import. -/
def rankRecordsOf (e : EmpiricalV2.Expected) {r d k : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet e.evaluationSize e.classes} {design : Design unit k}
    {grid : ParameterGrid r d} (_evaluation : EmpiricalV2.EvaluationChecks e s)
    (method : Method) (convention : CoefficientConvention)
    (results : Fin r × Fin d × Fin k → RankImportResult e.evaluationSize e.classes) :
    RecordPremise.PredictionRecords s design grid :=
  ⟨method, convention, fun i => rankEntry (results i)⟩

/-- The prediction-record premise holds exactly when every designated index
has an accepted prediction result with the same prediction table. No loss
records or numerical comparison are included in this characterization. -/
theorem rankRecordsOf_measures_iff (e : EmpiricalV2.Expected) {r d k : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet e.evaluationSize e.classes} {design : Design unit k}
    {grid : ParameterGrid r d} (hs : EmpiricalV2.EvaluationChecks e s)
    (method : Method) (convention : CoefficientConvention)
    (results : Fin r × Fin d × Fin k → RankImportResult e.evaluationSize e.classes)
    (measure : Fin r × Fin d × Fin k → RankedPredictions e.evaluationSize e.classes) :
    RecordPremise.PredictionRecords.Measures
      (rankRecordsOf e hs method convention results : RecordPremise.PredictionRecords s design grid)
      ⟨method, convention⟩ measure ↔
        ∀ i, ∃ epoch, results i = .ok (epoch, measure i) := by
  constructor
  · intro h i
    have hp : (rankEntry (results i)).payload = some (measure i) := (h.supplies i).2
    cases hr : results i with
    | error error => simp [hr, rankEntry] at hp
    | ok value =>
        rcases value with ⟨epoch, p⟩
        simp only [hr, rankEntry, Option.some.injEq] at hp
        exact ⟨epoch, by simpa [hp] using hr⟩
  · intro h
    refine ⟨rfl, rfl, fun i => ?_⟩
    obtain ⟨epoch, hi⟩ := h i
    simp [rankRecordsOf, rankEntry, hi]

end AdamW.Execution
