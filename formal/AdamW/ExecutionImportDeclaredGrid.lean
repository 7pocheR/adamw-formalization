import AdamW.ExecutionImportDeclaredEndpoint

/-!
# Finite grid comparisons from the same decoded documents

Each cell is imported under its own declared coordinate key. The full
experiment record must equal the designated record, so a caller cannot
substitute another design, method, seed domain or option declaration. The
importer also checks the designation's nominal coordinates, option tokens and
loaded words. Every cell and checkpoint remains in the finite domain.

The existing endpoint and grid-minimum functions consume only the successfully
imported predictions. Completeness is checked, not assumed as an empirical
numerical conclusion. Budgets and permitted capture choices remain declared;
their runtime meaning and execution provenance are separate obligations.
Checking keys and options does not authenticate capture payloads: replacing
the payload while retaining its declared association is an execution-evidence
question, not something document consistency alone can exclude.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode ExperimentComparisons ExperimentDesign

/-- The same documents for the whole grid, with an explicit seed and per-cell
segment/capture selections. These choices do not establish independence or
historical execution. -/
structure DeclaredGridInput (r d : ℕ) where
  expectedBytes : List UInt8
  observedBytes : List UInt8
  seed : String
  segment : Fin r × Fin d → ℕ
  positions : Fin r × Fin d → List ℕ

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

def DeclaredGridInput.key (input : DeclaredGridInput r d) (experiment : ExperimentRecord)
    (cell : Fin r × Fin d) : EmpiricalV2.RunKey :=
  { experiment := experiment.id, seed := input.seed, rate := cell.1.val,
    decay := cell.2.val }

def DeclaredGridInput.source (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord) (cell : Fin r × Fin d) : Option DeclaredRankSource :=
  readDeclaredRankSource e des input.expectedBytes input.observedBytes
    (input.key experiment cell) (input.segment cell) (input.positions cell)

def DeclaredGridInput.result (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length) :
    RankImportResult e.evaluationSize e.classes :=
  match input.source e des experiment (i.1, i.2.1) with
  | none => .error .wrongRunIdentity
  | some source =>
      if source.declaration.experiment = experiment then
        assessDeclaredRank e source i.2.2.val
      else .error .wrongExperiment

/-- An unavailable source remains a failure at every checkpoint. -/
theorem DeclaredGridInput.result_of_none (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (hs : input.source e des experiment (i.1, i.2.1) = none) :
    input.result e des experiment i = .error .wrongRunIdentity := by
  simp only [DeclaredGridInput.result, hs]

/-- A checked source with the designated experiment has exactly its rank assessment,
including any failure. -/
theorem DeclaredGridInput.result_of_source (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (source : DeclaredRankSource)
    (hs : input.source e des experiment (i.1, i.2.1) = some source)
    (he : source.declaration.experiment = experiment) :
    input.result e des experiment i = assessDeclaredRank e source i.2.2.val := by
  simp only [DeclaredGridInput.result, hs, he, ↓reduceIte]

/-- A decoded source cannot be relabelled with a different experiment. -/
theorem DeclaredGridInput.result_of_wrong_experiment (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (source : DeclaredRankSource)
    (hs : input.source e des experiment (i.1, i.2.1) = some source)
    (he : source.declaration.experiment ≠ experiment) :
    input.result e des experiment i = .error .wrongExperiment := by
  simp only [DeclaredGridInput.result, hs, he, ↓reduceIte]

theorem DeclaredGridInput.result_ok (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (epoch : ℕ) (predictions : RankedPredictions e.evaluationSize e.classes) :
    input.result e des experiment i = .ok (epoch, predictions) ↔
      ∃ source, input.source e des experiment (i.1, i.2.1) = some source ∧
        source.declaration.experiment = experiment ∧
        assessDeclaredRank e source i.2.2.val = .ok (epoch, predictions) := by
  unfold DeclaredGridInput.result
  cases hr : input.source e des experiment (i.1, i.2.1) with
  | none => simp
  | some source =>
      by_cases he : source.declaration.experiment = experiment <;> simp [he]

def DeclaredGridInput.records (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design) :
    RecordPremise.PredictionRecords des.context.input.evaluation
      (experiment.design.toDesign valid) des.grid :=
  rankRecordsOf e hs experiment.method experiment.convention (input.result e des experiment)

/-- The curve used by later selection is the prediction table of the original
successful source assessment at this cell and checkpoint. -/
theorem DeclaredGridInput.complete_at (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (hc : complete (input.records e des hs experiment valid).entries = true)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length) :
    ∃ source epoch,
      input.source e des experiment (i.1, i.2.1) = some source ∧
      source.declaration.experiment = experiment ∧
      assessDeclaredRank e source i.2.2.val =
        .ok (epoch, (((input.records e des hs experiment valid).experiment hc).curves
          i.1 i.2.1).predictions i.2.2) := by
  have hm := RecordPremise.PredictionRecords.measures_of_complete
    (input.records e des hs experiment valid) hc
  obtain ⟨epoch, hp⟩ := (rankRecordsOf_measures_iff e hs experiment.method
    experiment.convention (input.result e des experiment) _).mp hm i
  obtain ⟨source, hsource, he, ha⟩ := (input.result_ok e des experiment i epoch _).mp hp
  exact ⟨source, epoch, hsource, he, ha⟩

/-- A failed cell/checkpoint prevents completion of the original finite table;
it cannot be removed before taking the grid minimum. -/
theorem DeclaredGridInput.failed_incomplete (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (error : RankImportError) (h : input.result e des experiment i = .error error) :
    complete (input.records e des hs experiment valid).entries = false := by
  apply Bool.eq_false_iff.mpr
  intro hc
  have hm := RecordPremise.PredictionRecords.measures_of_complete
    (input.records e des hs experiment valid) hc
  exact rankEntry_error_not_supplies (input.result e des experiment) i error h _ hm.supplies

def DeclaredGridInput.best? (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric) :
    Option (BestSummary r d experiment.design.checkpoints.length) :=
  if hc : complete (input.records e des hs experiment valid).entries = true then
    ((input.records e des hs experiment valid).experiment hc).bestSummary metric
  else none

/-- An error at any declared cell and checkpoint prevents a grid comparison. -/
theorem DeclaredGridInput.best?_none_of_error (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (i : Fin r × Fin d × Fin experiment.design.checkpoints.length)
    (error : RankImportError) (h : input.result e des experiment i = .error error) :
    input.best? e des hs experiment valid metric = none := by
  have hc := input.failed_incomplete e des hs experiment valid i error h
  simp only [DeclaredGridInput.best?, hc, Bool.false_eq_true, ↓reduceDIte]

theorem DeclaredGridInput.best?_eq_some (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (report : BestSummary r d experiment.design.checkpoints.length) :
    input.best? e des hs experiment valid metric = some report ↔
      ∃ hc : complete (input.records e des hs experiment valid).entries = true,
        ((input.records e des hs experiment valid).experiment hc).bestSummary metric =
          some report := by
  by_cases hc : complete (input.records e des hs experiment valid).entries = true <;>
    simp [DeclaredGridInput.best?, hc]

/-- Every minimizer is selected from the computed endpoint rates and at least
one minimizer exists. No comparison or numerical optimum is a premise. -/
theorem DeclaredGridInput.best?_witnesses (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (report : BestSummary r d experiment.design.checkpoints.length)
    (h : input.best? e des hs experiment valid metric = some report) :
    report.witnesses.Nonempty ∧ ∀ cell,
      cell ∈ report.witnesses ↔ (report.endpoints cell).rate = report.minimumRate := by
  obtain ⟨hc, hb⟩ := (input.best?_eq_some e des hs experiment valid metric report).mp h
  exact Experiment.bestSummary_witnesses _ metric hb

/-- Every endpoint in the returned grid summary is the selected endpoint of
the corresponding imported curve, including cells that do not minimize it. -/
theorem DeclaredGridInput.best?_endpoints (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (report : BestSummary r d experiment.design.checkpoints.length)
    (h : input.best? e des hs experiment valid metric = some report) :
    ∃ hc : complete (input.records e des hs experiment valid).entries = true,
      ∀ cell : Fin r × Fin d,
        endpoint experiment.design.rule metric
          (((input.records e des hs experiment valid).experiment hc).curves cell.1 cell.2) =
            some (report.endpoints cell) ∧
        (report.endpoints cell).checkpoint.val ∈ experiment.design.eligible ∧
        (report.endpoints cell).budget ≤ experiment.design.horizon.value := by
  obtain ⟨hc, hb⟩ := (input.best?_eq_some e des hs experiment valid metric report).mp h
  refine ⟨hc, fun cell => ?_⟩
  have hp := Experiment.bestSummary_endpoint _ metric hb cell
  exact ⟨hp.1, (experiment.design.toDesign_eligible_iff valid _).mp hp.2.1, hp.2.2⟩

/-- Successful nonempty selection establishes that the designated experiment
record really is the one decoded from the supplied declaration. In particular,
matching the grid's numerical values alone is insufficient: declaration
agreement also retains tokens, loaded words, method and conditions. -/
theorem DeclaredGridInput.best?_declaration (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (report : BestSummary r d experiment.design.checkpoints.length)
    (h : input.best? e des hs experiment valid metric = some report) :
    ∃ declared, readValidExpectedBytes input.expectedBytes = some declared ∧
      declared.findExperiment experiment.id = some experiment ∧
      des.DeclarationAgrees experiment := by
  obtain ⟨hc, hb⟩ := (input.best?_eq_some e des hs experiment valid metric report).mp h
  obtain ⟨⟨cell, _⟩, _⟩ := Experiment.bestSummary_witnesses _ metric hb
  obtain ⟨source, _, hsource, he, _⟩ := input.complete_at e des hs experiment valid hc
    (cell.1, cell.2, (report.endpoints cell).checkpoint)
  have hr := (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mp hsource
  have hd := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp hr.1
  refine ⟨source.declaration.expected, hd.1, ?_, ?_⟩
  · simpa only [DeclaredGridInput.key, he] using hd.2.2.1
  · simpa only [he] using hd.2.2.2.2.2.1

/-- Endpoint error rates, including non-minimizing cells, are projected from
their own source captures. This is an equality proved from the importer and
selection computation, not an assumed measurement-to-conclusion equality. -/
theorem DeclaredGridInput.best?_rates (input : DeclaredGridInput r d)
    (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (hs : EmpiricalV2.EvaluationChecks e des.context.input.evaluation)
    (experiment : ExperimentRecord) (valid : DesignValid experiment.design)
    (metric : ClassificationMetric)
    (report : BestSummary r d experiment.design.checkpoints.length)
    (h : input.best? e des hs experiment valid metric = some report)
    (cell : Fin r × Fin d) :
    ∃ source checkpoint capture entry,
      input.source e des experiment cell = some source ∧
      source.declaration.experiment = experiment ∧
      experiment.design.checkpoints[(report.endpoints cell).checkpoint.val]? = some checkpoint ∧
      source.selected.captures[(report.endpoints cell).checkpoint.val]? = some (capture, entry) ∧
      source.selected.Belongs capture entry ∧
      ∃ counts : EmpiricalV2.CountsResult e
          (source.selected.request (report.endpoints cell).checkpoint.val capture) entry,
        EmpiricalV2.projectCounts e
          (source.selected.request (report.endpoints cell).checkpoint.val capture) entry = some counts ∧
        readEpoch counts.payload.test.epoch = some checkpoint.epoch ∧
        (report.endpoints cell).rate = counts.counts.rate metric := by
  obtain ⟨hc, hb⟩ := (input.best?_eq_some e des hs experiment valid metric report).mp h
  have hend := (Experiment.bestSummary_endpoint _ metric hb cell).1
  have hr := (endpoint_eq_some_iff _ _ _ _).mp hend
  obtain ⟨source, epoch, hsource, he, hp⟩ := input.complete_at e des hs experiment valid hc
    (cell.1, cell.2, (report.endpoints cell).checkpoint)
  obtain ⟨checkpoint, capture, entry, hk, hx, hmem, hep, hi⟩ := assessDeclaredRank_ok.mp hp
  obtain ⟨counts, hcounts, _, hepoch, hpredict⟩ := importRanks_iff.mp hi
  have heval := evaluationChecks_unique hs counts.evaluation.property
  refine ⟨source, checkpoint, capture, entry, hsource, he, ?_, hx, hmem,
    counts, hcounts, ?_, ?_⟩
  · simpa only [he] using hk
  · simpa only [hep] using hepoch
  · rw [hr.2.2.2, hpredict]
    change (checkedCounts des.context.input.evaluation counts.predictions).rate metric =
      (checkedCounts counts.evaluation.val counts.predictions).rate metric
    rw [heval]

end AdamW.Execution
