import AdamW.ExecutionImportExpected
import AdamW.ExecutionImportRanks

/-!
# Classification import from declared and observed documents

The declaration, options and explicitly selected captures come from the same
decoded documents. Classification does not require a training pass or loss.
The declared checkpoint array fixes the result domain; a failed rank projection
remains at its original index. Observed test epochs are compared with declared
epochs, not with budgets or wrapper update counts. Sparse checkpoints are
therefore allowed without inventing intermediate measurements.

This is a partial fresh-run import, not complete format conformance or evidence
of execution. Artifact resolution, generator behavior, attachment/status
conformance and scientific budget correspondence remain separate requirements.
Reference identifiers are not authenticated by decoding.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode

structure DeclaredRankSource where
  declaration : ImportDeclaration
  selected : RunCaptures

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

/-- Check source association without asking for any training-loss projection. -/
def readDeclaredRankSource (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option DeclaredRankSource := do
  let declared ← readImportDeclaration e des expectedBytes observedBytes key segment
  let (_, episode, context) ← declared.observed.segmentContext key segment
  if observedFreshChecks declared.observed e segment episode context ∧
      observedOptionsAgree des key context = true ∧ des.Agrees then
    let selected ← selectObservedRun declared.observed key segment positions
    if selected.captures.length = declared.experiment.design.checkpoints.length then
      some ⟨declared, selected⟩
    else none
  else none

def DeclaredRankSourceFields (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ)
    (out : DeclaredRankSource) : Prop :=
  readImportDeclaration e des expectedBytes observedBytes key segment = some out.declaration ∧
  (∃ run episode context,
    out.declaration.observed.segmentContext key segment = some (run, episode, context) ∧
    observedFreshChecks out.declaration.observed e segment episode context ∧
    observedOptionsAgree des key context = true) ∧
  des.Agrees ∧
  selectObservedRun out.declaration.observed key segment positions = some out.selected ∧
  out.selected.captures.length = out.declaration.experiment.design.checkpoints.length

theorem readDeclaredRankSource_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (out : DeclaredRankSource) :
    readDeclaredRankSource e des expectedBytes observedBytes key segment positions = some out ↔
      DeclaredRankSourceFields e des expectedBytes observedBytes key segment positions out := by
  constructor
  · intro h
    unfold readDeclaredRankSource at h
    obtain ⟨declared, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨⟨run, episode, context⟩, hc, h⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at h
    split_ifs at h with checks
    · obtain ⟨selected, hs, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with length
      · cases Option.some.inj h
        exact ⟨hd, ⟨run, episode, context, hc, checks.1, checks.2.1⟩,
          checks.2.2, hs, length⟩
  · rintro ⟨hd, ⟨run, episode, context, hc, hf, ho⟩, ha, hs, hl⟩
    simp only [readDeclaredRankSource, hd, Option.bind_eq_bind, Option.bind_some, hc]
    rw [if_pos ⟨hf, ho, ha⟩, hs]
    simp only [Option.bind_some, if_pos hl]

/-- At this position the original entry and selected capture are retained.
The declared epoch is an independent field, not a conversion of its budget. -/
def assessDeclaredRank (e : EmpiricalV2.Expected) (source : DeclaredRankSource)
    (index : ℕ) : RankImportResult e.evaluationSize e.classes :=
  match source.declaration.experiment.design.checkpoints[index]?,
      source.selected.captures[index]? with
  | some checkpoint, some (capture, entry) =>
      if source.selected.Belongs capture entry then
        checkRankEpoch checkpoint.epoch
          (importRanks e (source.selected.request index capture) entry)
      else .error .foreignCapture
  | _, _ => .error .missingCheckpoint

theorem assessDeclaredRank_ok {source : DeclaredRankSource} {index epoch : ℕ}
    {p : RankedPredictions e.evaluationSize e.classes} :
    assessDeclaredRank e source index = .ok (epoch, p) ↔
      ∃ checkpoint capture entry,
        source.declaration.experiment.design.checkpoints[index]? = some checkpoint ∧
        source.selected.captures[index]? = some (capture, entry) ∧
        source.selected.Belongs capture entry ∧ checkpoint.epoch = epoch ∧
        importRanks e (source.selected.request index capture) entry = .ok (epoch, p) := by
  unfold assessDeclaredRank
  cases hc : source.declaration.experiment.design.checkpoints[index]? with
  | none => simp [hc]
  | some checkpoint =>
      cases he : source.selected.captures[index]? with
      | none => simp [he]
      | some item =>
          rcases item with ⟨capture, entry⟩
          by_cases hb : source.selected.Belongs capture entry
          · simp [he, hb, checkRankEpoch_ok]
          · simp [he, hb]

def DeclaredRankSource.results (e : EmpiricalV2.Expected) (source : DeclaredRankSource) :
    List (RankImportResult e.evaluationSize e.classes) :=
  (List.range source.declaration.experiment.design.checkpoints.length).map
    (assessDeclaredRank e source)

theorem DeclaredRankSource.results_length (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource) :
    (source.results e).length = source.declaration.experiment.design.checkpoints.length := by
  simp [DeclaredRankSource.results]

theorem DeclaredRankSource.results_at (e : EmpiricalV2.Expected) (source : DeclaredRankSource)
    (index : ℕ) (h : index < source.declaration.experiment.design.checkpoints.length) :
    (source.results e)[index]? = some (assessDeclaredRank e source index) := by
  simp [DeclaredRankSource.results, List.getElem?_map, List.getElem?_range h]

/-- An unsuccessful index remains a failed measurement at the same declared
position and cannot be omitted to make a complete curve. -/
theorem DeclaredRankSource.error_not_supplies (e : EmpiricalV2.Expected)
    (source : DeclaredRankSource)
    (index : Fin source.declaration.experiment.design.checkpoints.length)
    (error : RankImportError) (h : assessDeclaredRank e source index = .error error)
    (measure : Fin source.declaration.experiment.design.checkpoints.length →
      RankedPredictions e.evaluationSize e.classes) :
    ¬ RecordPremise.SuppliesMeasurements
      (fun i : Fin source.declaration.experiment.design.checkpoints.length =>
        rankEntry (assessDeclaredRank e source i)) measure :=
  rankEntry_error_not_supplies
    (fun i : Fin source.declaration.experiment.design.checkpoints.length =>
      assessDeclaredRank e source i) index error h measure

/-- Successful classifications come from entries of the same byte-decoded
document that passed declaration matching, at the selected checkpoint index. -/
theorem readDeclaredRankSource_origin {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {source : DeclaredRankSource}
    (h : readDeclaredRankSource e des expectedBytes observedBytes key segment positions =
      some source) :
    readObservedBytes observedBytes = some source.declaration.observed ∧
    ∃ run, source.declaration.observed.findRun key = some run ∧
      source.selected.document = source.declaration.observed.id ∧
      source.selected.segment = segment ∧
      source.selected.experiment = key.experiment ∧ source.selected.seed = key.seed ∧
      source.selected.rate = key.rate ∧ source.selected.decay = key.decay ∧
      List.Forall₂ (fun p entry =>
        selectObservedEntry source.declaration.observed run key p = some entry)
        positions.zipIdx source.selected.captures := by
  have hf := (readDeclaredRankSource_eq_some _ _ _ _ _ _ _ _).mp h
  have hd := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp hf.1
  obtain ⟨run, hr, hdoc, _, hseg, hex, hseed, hrate, hdecay, hentries⟩ :=
    selectObservedRun_fields _ _ _ _ _ hf.2.2.2.1
  exact ⟨hd.2.2.2.1, run, hr, hdoc, hseg, hex, hseed, hrate, hdecay, hentries⟩

def importDeclaredRanks (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    Option (List (RankImportResult e.evaluationSize e.classes)) :=
  (readDeclaredRankSource e des expectedBytes observedBytes key segment positions).map
    (DeclaredRankSource.results e)

theorem importDeclaredRanks_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ)
    (results : List (RankImportResult e.evaluationSize e.classes)) :
    importDeclaredRanks e des expectedBytes observedBytes key segment positions = some results ↔
      ∃ source, readDeclaredRankSource e des expectedBytes observedBytes key segment positions =
        some source ∧ source.results e = results :=
  Option.map_eq_some_iff

end AdamW.Execution
