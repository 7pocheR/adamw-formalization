import AdamW.ExecutionImportDeclaredRanks

/-!
# Endpoints computed from declared classification records

The checkpoint domain, eligible indices, selection rule and budgets are read
from the declaration. Predictions are extracted only when every declared
checkpoint has an accepted classification result. Selection and the reported
error rate are then computed by the existing finite-experiment definitions.
No equality with a separately supplied curve or numerical conclusion is a
premise. A failed checkpoint prevents this complete-curve import, even if it
would not have been selected.

Budgets remain declared quantities, distinct from the observed epoch. These
results do not establish their correspondence to runtime, update counters or
wall-clock time. Execution and the remaining import obligations are unchanged.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode ExperimentComparisons ExperimentDesign

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

theorem readDeclaredRankSource_design_valid
    {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {source : DeclaredRankSource}
    (h : readDeclaredRankSource e des expectedBytes observedBytes key segment positions =
      some source) : DesignValid source.declaration.experiment.design := by
  have hs := (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mp h
  have hd := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp hs.1
  have hv := ((readValidExpectedBytes_eq_some _ _).mp hd.1).2
  have hm := (uniqueBy_member hd.2.2.1).1
  exact (hv.2.1.2.1 _ hm).2.1

def DeclaredRankSource.entries (e : EmpiricalV2.Expected) (source : DeclaredRankSource) :
    Fin source.declaration.experiment.design.checkpoints.length →
      ResultEntry (RankedPredictions e.evaluationSize e.classes) :=
  fun i => rankEntry (assessDeclaredRank e source i)

def DeclaredRankSource.curve (e : EmpiricalV2.Expected) (source : DeclaredRankSource)
    (s : EvaluationSet e.evaluationSize e.classes)
    (_evaluation : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (allPresent : complete (source.entries e) = true) :
    Curve s (source.declaration.experiment.design.toPlan valid) :=
  ⟨extract (source.entries e) allPresent⟩

theorem DeclaredRankSource.curve_at (e : EmpiricalV2.Expected) (source : DeclaredRankSource)
    (s : EvaluationSet e.evaluationSize e.classes) (hs : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (allPresent : complete (source.entries e) = true)
    (i : Fin source.declaration.experiment.design.checkpoints.length) :
    ∃ epoch, assessDeclaredRank e source i =
      .ok (epoch, (source.curve e s hs valid allPresent).predictions i) := by
  have hp := (extract_preserves (source.entries e) allPresent i).2
  cases hr : assessDeclaredRank e source i with
  | error error => simp [DeclaredRankSource.entries, hr, rankEntry] at hp
  | ok value =>
      rcases value with ⟨epoch, ranks⟩
      simp only [DeclaredRankSource.entries, hr, rankEntry, Option.some.injEq] at hp
      exact ⟨epoch, by simpa [DeclaredRankSource.curve, hp] using hr⟩

theorem DeclaredRankSource.failed_incomplete (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource)
    (i : Fin source.declaration.experiment.design.checkpoints.length)
    (error : RankImportError) (h : assessDeclaredRank e source i = .error error) :
    complete (source.entries e) = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  exact source.error_not_supplies e i error h (extract (source.entries e) hc)
    (RecordPremise.supplies_extract hc)

/-- Both completeness and eligibility can fail. Neither failure manufactures an
endpoint or silently shortens the declaration's checkpoint domain. -/
def DeclaredRankSource.endpoint? (e : EmpiricalV2.Expected) (source : DeclaredRankSource)
    (s : EvaluationSet e.evaluationSize e.classes) (hs : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (metric : ClassificationMetric) :
    Option (EndpointReport source.declaration.experiment.design.checkpoints.length) :=
  if allPresent : complete (source.entries e) = true then
    endpoint source.declaration.experiment.design.rule metric
      (source.curve e s hs valid allPresent)
  else none

theorem DeclaredRankSource.endpoint?_eq_some (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource) (s : EvaluationSet e.evaluationSize e.classes)
    (hs : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (metric : ClassificationMetric)
    (report : EndpointReport source.declaration.experiment.design.checkpoints.length) :
    source.endpoint? e s hs valid metric = some report ↔
      ∃ allPresent : complete (source.entries e) = true,
        endpoint source.declaration.experiment.design.rule metric
          (source.curve e s hs valid allPresent) = some report := by
  by_cases hc : complete (source.entries e) = true <;>
    simp [DeclaredRankSource.endpoint?, hc]

theorem DeclaredRankSource.endpoint?_failed (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource) (s : EvaluationSet e.evaluationSize e.classes)
    (hs : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (metric : ClassificationMetric)
    (i : Fin source.declaration.experiment.design.checkpoints.length)
    (error : RankImportError) (h : assessDeclaredRank e source i = .error error) :
    source.endpoint? e s hs valid metric = none := by
  simp [DeclaredRankSource.endpoint?, source.failed_incomplete e i error h]

/-- The selected rate is the count projection of the original capture at the
selected declared checkpoint. Budget and eligibility come from that same
declaration; epoch equality is checked independently by the rank importer. -/
theorem DeclaredRankSource.endpoint?_origin (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource) (s : EvaluationSet e.evaluationSize e.classes)
    (hs : EmpiricalV2.EvaluationChecks e s)
    (valid : DesignValid source.declaration.experiment.design)
    (metric : ClassificationMetric)
    (report : EndpointReport source.declaration.experiment.design.checkpoints.length)
    (h : source.endpoint? e s hs valid metric = some report) :
    report.checkpoint.val ∈ source.declaration.experiment.design.eligible ∧
    report.budget = (source.declaration.experiment.design.checkpointAt report.checkpoint).budget.value ∧
    report.budget ≤ source.declaration.experiment.design.horizon.value ∧
    report.reportedMetric = metric ∧
    ∃ checkpoint capture entry,
      source.declaration.experiment.design.checkpoints[report.checkpoint.val]? = some checkpoint ∧
      source.selected.captures[report.checkpoint.val]? = some (capture, entry) ∧
      source.selected.Belongs capture entry ∧
      ∃ counts : EmpiricalV2.CountsResult e
          (source.selected.request report.checkpoint.val capture) entry,
        EmpiricalV2.projectCounts e (source.selected.request report.checkpoint.val capture) entry =
          some counts ∧
        readEpoch counts.payload.test.epoch = some checkpoint.epoch ∧
        report.rate = counts.counts.rate metric := by
  obtain ⟨hc, he⟩ := (source.endpoint?_eq_some e s hs valid metric report).mp h
  have hd := source.declaration.experiment.design.endpoint_declared valid metric
    (source.curve e s hs valid hc) he
  have hr := (endpoint_eq_some_iff _ _ _ _).mp he
  obtain ⟨epoch, hi⟩ := source.curve_at e s hs valid hc report.checkpoint
  obtain ⟨checkpoint, capture, entry, hk, hx, hb, hep, hp⟩ := assessDeclaredRank_ok.mp hi
  obtain ⟨counts, hcounts, _, hepoch, hpredict⟩ := importRanks_iff.mp hp
  have heval := evaluationChecks_unique hs counts.evaluation.property
  refine ⟨hd.1, hd.2.1, hd.2.2, hr.2.2.1, checkpoint, capture, entry, hk, hx, hb,
    counts, hcounts, ?_, ?_⟩
  · simpa [hep] using hepoch
  · rw [hr.2.2.2, hpredict]
    change (checkedCounts s counts.predictions).rate metric =
      (checkedCounts counts.evaluation.val counts.predictions).rate metric
    rw [heval]

/-- A report and its retained decoded source. Successful construction is
established by `readDeclaredRankEndpoint_eq_some`, not by this record type. -/
structure DeclaredRankEndpoint where
  source : DeclaredRankSource
  report : EndpointReport source.declaration.experiment.design.checkpoints.length

def readDeclaredRankEndpoint (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ)
    (s : EvaluationSet e.evaluationSize e.classes) (hs : EmpiricalV2.EvaluationChecks e s)
    (metric : ClassificationMetric) : Option DeclaredRankEndpoint := do
  let source ← readDeclaredRankSource e des expectedBytes observedBytes key segment positions
  if valid : DesignValid source.declaration.experiment.design then
    let report ← source.endpoint? e s hs valid metric
    some ⟨source, report⟩
  else none

theorem readDeclaredRankEndpoint_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ)
    (s : EvaluationSet e.evaluationSize e.classes) (hs : EmpiricalV2.EvaluationChecks e s)
    (metric : ClassificationMetric) (out : DeclaredRankEndpoint) :
    readDeclaredRankEndpoint e des expectedBytes observedBytes key segment positions s hs metric =
        some out ↔
      readDeclaredRankSource e des expectedBytes observedBytes key segment positions =
        some out.source ∧
      ∃ valid, out.source.endpoint? e s hs valid metric = some out.report := by
  constructor
  · intro h
    unfold readDeclaredRankEndpoint at h
    obtain ⟨source, hr, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with valid
    · obtain ⟨report, he, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      exact ⟨hr, valid, he⟩
  · rintro ⟨hr, valid, he⟩
    simp only [readDeclaredRankEndpoint, hr, Option.bind_eq_bind, Option.bind_some]
    rw [dif_pos valid, he]
    simp only [Option.bind_some]

theorem readDeclaredRankEndpoint_source
    {des : ImportDesignation C σ ρ m e r d} {expectedBytes observedBytes : List UInt8}
    {key : EmpiricalV2.RunKey} {segment : ℕ} {positions : List ℕ}
    {s : EvaluationSet e.evaluationSize e.classes} {hs : EmpiricalV2.EvaluationChecks e s}
    {metric : ClassificationMetric} {out : DeclaredRankEndpoint}
    (h : readDeclaredRankEndpoint e des expectedBytes observedBytes key segment positions s hs metric =
      some out) :
    readDeclaredRankSource e des expectedBytes observedBytes key segment positions = some out.source :=
  ((readDeclaredRankEndpoint_eq_some _ _ _ _ _ _ _ _ _ _ _).mp h).1

end AdamW.Execution
