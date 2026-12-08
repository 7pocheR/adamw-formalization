import AdamW.ExecutionImportDeclaredRanks

/-!
# Diagnostics of declared rank-source imports

`readImportDeclarationE` and `readDeclaredRankSourceE` make the reader calls and checks of
`readImportDeclaration` and `readDeclaredRankSource`, in the same order. Where those functions
return `none`, these report the first failing check.

* Declaration stage:
  - the Expected bytes: wire document, Expected record, then the three conjuncts of
    `ExpectedRecord.Valid` (collections, local validity, references);
  - projection of the key's experiment to the designated Expected subrecord;
  - lookup of the declared experiment;
  - the Observed bytes: wire document, then Observed record;
  - the run key and segment index: run, segment, declared cell, context, then option words;
  - the expected run and entry domains;
  - the designation's agreement with the declared experiment: rate and decay coordinates,
    interpreted options, method and convention, then conditions.
* Rank-source stage:
  - resolution of the segment's context;
  - the fresh-run checks;
  - observed-option agreement: designated grid indices, designated seed, modeled options,
    then the `LR` and `weightDecay` words;
  - the designation's agreement with the declared data;
  - capture selection;
  - the checkpoint count.

Conjunctions are checked from left to right. A failure records only values that the failing
check read: the run key, the segment index, the context identifier and counts. These are not
positions in the documents, and the failures are not the version-2 diagnostic report.

Erasing the failures gives exactly the existing `Option` results, including the returned
records (`readImportDeclarationE_toOption`, `readDeclaredRankSourceE_toOption`). The accepted
inputs and the accepted values are therefore unchanged. The stage theorems state which checks
produce a reported failure.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode

/-! ## Failures -/

/-- The first failing stage of reading Expected bytes. -/
inductive ExpectedBytesFailure where
  /-- The bytes are not a canonical wire document. -/
  | notDocument
  /-- The document is not an Expected record. -/
  | recordRejected
  /-- `ExpectedRecord.CollectionsValid` fails. -/
  | collectionsInvalid
  /-- `ExpectedRecord.LocalValid` fails. -/
  | localInvalid
  /-- `ExpectedRecord.ReferencesValid` fails. -/
  | referencesInvalid
  deriving DecidableEq, Repr

/-- The first failing stage of reading Observed bytes. -/
inductive ObservedBytesFailure where
  /-- The bytes are not a canonical wire document. -/
  | notDocument
  /-- The document is not an Observed record. -/
  | recordRejected
  deriving DecidableEq, Repr

/-- Why the declaration does not give the designated Expected subrecord for the key's
experiment. -/
inductive ProjectionFailure where
  /-- No unique experiment has the identifier. -/
  | undeclared
  /-- The experiment is declared, but no subrecord is projected. -/
  | unresolved
  /-- A subrecord is projected and differs from the designated one. -/
  | differs
  deriving DecidableEq, Repr

/-- The first failing step of matching the run key and segment index to a declared cell. -/
inductive RunSegmentFailure where
  /-- No unique run has the key. -/
  | runMissing
  /-- The run has `segments` segments, none at the index. -/
  | segmentMissing (segments : ℕ)
  /-- The key's experiment, seed identifier, rate index or decay index is not declared. -/
  | cellUndeclared
  /-- No unique context has the segment's context identifier. -/
  | contextMissing (context : String)
  /-- The context's `LR`, `weightDecay` or expected option values do not match the cell. -/
  | optionWords (context : String)
  deriving DecidableEq, Repr

/-- The declared domain that is not observed exactly once, with the numbers of declared and
observed keys. -/
inductive DomainFailure where
  | runs (declared observed : ℕ)
  | entries (declared observed : ℕ)
  deriving DecidableEq, Repr

/-- The first failing part of the designation's agreement with the declared experiment. -/
inductive DesignationFailure where
  /-- The rate coordinates differ; the numbers of declared and designated rates. -/
  | rates (declared designated : ℕ)
  /-- The decay coordinates differ; the numbers of declared and designated decays. -/
  | decays (declared designated : ℕ)
  /-- The base options are outside the interpreted domain. -/
  | notInterpreted
  /-- The base options do not admit the declared method and convention. -/
  | methodNotDeclared
  /-- The declared conditions do not match the base options. -/
  | conditions
  deriving DecidableEq, Repr

/-- A failure of the declaration stage. -/
inductive DeclarationError where
  | expectedBytes (failure : ExpectedBytesFailure)
  | projection (experiment : String) (failure : ProjectionFailure)
  | experimentLookup (experiment : String)
  | observedBytes (failure : ObservedBytesFailure)
  | runSegment (key : EmpiricalV2.RunKey) (segment : ℕ) (failure : RunSegmentFailure)
  | domain (failure : DomainFailure)
  | designation (experiment : String) (failure : DesignationFailure)
  deriving DecidableEq, Repr

/-- The first failing fresh-run check. -/
inductive FreshFailure where
  /-- The Observed document references another Expected document. -/
  | expectedReference
  /-- The Observed document has another purpose. -/
  | purpose
  /-- The segment's stored ordinal is not its index. -/
  | ordinal (stored : ℕ)
  /-- The segment does not start fresh. -/
  | notFresh
  /-- The segment's restore record is not the fresh-segment reason. -/
  | restore
  /-- `contextTagsApplicable` fails for the context. -/
  | contextTags
  /-- `contextSitesCorrect` fails for the context. -/
  | contextSites
  deriving DecidableEq, Repr

/-- The first failing part of observed-option agreement. -/
inductive OptionFailure where
  /-- The rate index is not below the designated number of rates. -/
  | rateOutsideGrid (rates : ℕ)
  /-- The decay index is not below the designated number of decays. -/
  | decayOutsideGrid (decays : ℕ)
  /-- The seed identifier has no designated seed. -/
  | seedUndesignated
  /-- `ObservedOptions.agrees` fails for the designated options of the cell and seed. -/
  | modeledOptions
  /-- The `LR` word is not the designated loaded word. -/
  | rateWord
  /-- The `weightDecay` word is not the designated loaded word. -/
  | decayWord
  deriving DecidableEq, Repr

/-- The first failing conjunct of `ImportDesignation.Agrees`. -/
inductive DataFailure where
  | evaluation
  | trainingBatchSize
  | conditionBatchSize
  | crops
  | notSeparated
  | notStrictlyChecked
  deriving DecidableEq, Repr

/-- A failure of the rank-source stage. -/
inductive RankSourceError where
  | segmentContext (key : EmpiricalV2.RunKey) (segment : ℕ)
  | fresh (key : EmpiricalV2.RunKey) (segment : ℕ) (context : String) (failure : FreshFailure)
  | observedOptions (key : EmpiricalV2.RunKey) (segment : ℕ) (context : String)
      (failure : OptionFailure)
  | designationData (failure : DataFailure)
  | captureSelection (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ)
  | checkpointCount (key : EmpiricalV2.RunKey) (segment selected declared : ℕ)
  deriving DecidableEq, Repr

/-- The first failure of a declared rank-source import. -/
inductive DeclaredSourceError where
  | declaration (error : DeclarationError)
  | source (error : RankSourceError)
  deriving DecidableEq, Repr

/-- The failure of a result, if it is one. -/
def errorOf {ε α : Type*} : Except ε α → Option ε
  | .error failure => some failure
  | .ok _ => none

theorem except_toOption_eq_some {ε α : Type*} (x : Except ε α) (a : α) :
    x.toOption = some a ↔ x = .ok a := by
  cases x with
  | error failure =>
      constructor
      · intro h
        cases h
      · intro h
        cases h
  | ok b =>
      constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl

theorem toOption_mapError {ε ε' α : Type*} (f : ε → ε') (x : Except ε α) :
    (x.mapError f).toOption = x.toOption := by
  cases x <;> rfl

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

/-! ## Document readers -/

/-- `readValidExpectedBytes` with its stages separated. -/
def readValidExpectedBytesE (bytes : List UInt8) : Except ExpectedBytesFailure ExpectedRecord :=
  match EmpiricalWire.decode bytes with
  | none => .error .notDocument
  | some tree =>
      match readExpectedRecord tree with
      | none => .error .recordRejected
      | some declared =>
          if declared.CollectionsValid then
            if declared.LocalValid then
              if declared.ReferencesValid then .ok declared
              else .error .referencesInvalid
            else .error .localInvalid
          else .error .collectionsInvalid

theorem readValidExpectedBytesE_toOption (bytes : List UInt8) :
    (readValidExpectedBytesE bytes).toOption = readValidExpectedBytes bytes := by
  unfold readValidExpectedBytesE readValidExpectedBytes readExpectedBytes
  cases EmpiricalWire.decode bytes with
  | none => rfl
  | some tree =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases readExpectedRecord tree with
      | none => rfl
      | some declared =>
          simp only [keep]
          by_cases h1 : declared.CollectionsValid
          · by_cases h2 : declared.LocalValid
            · by_cases h3 : declared.ReferencesValid
              · have hv : declared.Valid := ⟨h1, h2, h3⟩
                rw [if_pos h1, if_pos h2, if_pos h3, if_pos hv]
                rfl
              · have hv : ¬ declared.Valid := fun hv => h3 hv.2.2
                rw [if_pos h1, if_pos h2, if_neg h3, if_neg hv]
                rfl
            · have hv : ¬ declared.Valid := fun hv => h2 hv.2.1
              rw [if_pos h1, if_neg h2, if_neg hv]
              rfl
          · have hv : ¬ declared.Valid := fun hv => h1 hv.1
            rw [if_neg h1, if_neg hv]
            rfl

/-- The wire decoder is the first stage of the Expected reader. -/
theorem readValidExpectedBytesE_notDocument (bytes : List UInt8) :
    readValidExpectedBytesE bytes = .error .notDocument ↔ EmpiricalWire.decode bytes = none := by
  unfold readValidExpectedBytesE
  cases EmpiricalWire.decode bytes with
  | none => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | some tree =>
      constructor
      · intro h
        dsimp only at h
        cases hr : readExpectedRecord tree with
        | none =>
            rw [hr] at h
            cases h
        | some declared =>
            rw [hr] at h
            dsimp only at h
            by_cases h1 : declared.CollectionsValid
            · rw [if_pos h1] at h
              by_cases h2 : declared.LocalValid
              · rw [if_pos h2] at h
                by_cases h3 : declared.ReferencesValid
                · rw [if_pos h3] at h
                  cases h
                · rw [if_neg h3] at h
                  cases h
              · rw [if_neg h2] at h
                cases h
            · rw [if_neg h1] at h
              cases h
      · intro h
        cases h

/-- `readObservedBytes` with its stages separated. -/
def readObservedBytesE (bytes : List UInt8) :
    Except ObservedBytesFailure EmpiricalV2.ObservedRecord :=
  match EmpiricalWire.decode bytes with
  | none => .error .notDocument
  | some tree =>
      match readObservedRecord tree with
      | none => .error .recordRejected
      | some observed => .ok observed

theorem readObservedBytesE_toOption (bytes : List UInt8) :
    (readObservedBytesE bytes).toOption = readObservedBytes bytes := by
  unfold readObservedBytesE readObservedBytes
  cases EmpiricalWire.decode bytes with
  | none => rfl
  | some tree =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases readObservedRecord tree with
      | none => rfl
      | some observed => rfl

/-- `matchRunSegment` with its steps separated. -/
def matchRunSegmentE (doc : EmpiricalV2.ObservedRecord) (experiment : ExperimentRecord)
    (key : EmpiricalV2.RunKey) (index : ℕ) :
    Except RunSegmentFailure (EmpiricalV2.MatchedRunContext experiment) :=
  match doc.findRun key with
  | none => .error .runMissing
  | some run =>
      match run.segments[index]? with
      | none => .error (.segmentMissing run.segments.length)
      | some segment =>
          match readDeclaredRunCell experiment key with
          | none => .error .cellUndeclared
          | some cell =>
              match doc.findContext segment.context with
              | none => .error (.contextMissing segment.context)
              | some context =>
                  if experimentCellOptionsMatch experiment cell.rate cell.decay
                      context.options = true then
                    .ok ⟨cell, context⟩
                  else .error (.optionWords segment.context)

theorem matchRunSegmentE_toOption (doc : EmpiricalV2.ObservedRecord)
    (experiment : ExperimentRecord) (key : EmpiricalV2.RunKey) (index : ℕ) :
    (matchRunSegmentE doc experiment key index).toOption =
      matchRunSegment doc experiment key index := by
  unfold matchRunSegmentE matchRunSegment matchRunContext
  cases doc.findRun key with
  | none => rfl
  | some run =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases run.segments[index]? with
      | none => rfl
      | some segment =>
          simp only [Option.bind_some]
          cases readDeclaredRunCell experiment key with
          | none => rfl
          | some cell =>
              simp only [Option.bind_some]
              cases doc.findContext segment.context with
              | none => rfl
              | some context =>
                  simp only [Option.bind_some]
                  by_cases ho : experimentCellOptionsMatch experiment cell.rate cell.decay
                      context.options = true
                  · rw [if_pos ho, if_pos ho]
                    rfl
                  · rw [if_neg ho, if_neg ho]
                    rfl

/-! ## Checks with their first failing part -/

/-- Classification of a failed projection gate by the same projection and lookup. -/
def projectionFailure (declared : ExpectedRecord) (document : EmpiricalV2.Ref)
    (experiment : String) : ProjectionFailure :=
  match declared.project document experiment with
  | some _ => .differs
  | none =>
      match declared.findExperiment experiment with
      | none => .undeclared
      | some _ => .unresolved

/-- The first failing conjunct of `expectedDomain`. -/
def domainFailure (experiments : List ExperimentRecord) (doc : EmpiricalV2.ObservedRecord) :
    Option DomainFailure :=
  if EmpiricalV2.ExactDomain (experiments.flatMap ExperimentRecord.runKeys)
      (doc.runs.map EmpiricalV2.RunRecord.key) then
    if EmpiricalV2.ExactDomain (experiments.flatMap ExperimentRecord.entryKeys)
        (doc.entries.map EmpiricalV2.EntryRecord.key) then none
    else some (.entries (experiments.flatMap ExperimentRecord.entryKeys).length
      doc.entries.length)
  else some (.runs (experiments.flatMap ExperimentRecord.runKeys).length doc.runs.length)

theorem domainFailure_eq_none (experiments : List ExperimentRecord)
    (doc : EmpiricalV2.ObservedRecord) :
    domainFailure experiments doc = none ↔ expectedDomain experiments doc := by
  unfold domainFailure expectedDomain
  by_cases h1 : EmpiricalV2.ExactDomain (experiments.flatMap ExperimentRecord.runKeys)
      (doc.runs.map EmpiricalV2.RunRecord.key)
  · rw [if_pos h1]
    by_cases h2 : EmpiricalV2.ExactDomain (experiments.flatMap ExperimentRecord.entryKeys)
        (doc.entries.map EmpiricalV2.EntryRecord.key)
    · rw [if_pos h2]
      exact ⟨fun _ => ⟨h1, h2⟩, fun _ => rfl⟩
    · rw [if_neg h2]
      exact ⟨(fun h => by cases h), fun h => absurd h.2 h2⟩
  · rw [if_neg h1]
    exact ⟨(fun h => by cases h), fun h => absurd h.1 h1⟩

/-- The first failing conjunct of `ImportDesignation.DeclarationAgrees`. -/
def designationFailure (des : ImportDesignation C σ ρ m e r d) (experiment : ExperimentRecord) :
    Option DesignationFailure :=
  if experiment.rates.map declaredCoordinateIdentity = des.declaredRates then
    if experiment.decays.map declaredCoordinateIdentity = des.declaredDecays then
      if des.base.Interpreted then
        if des.base.Declares experiment.method experiment.convention then
          if des.base.MatchesConditions e.trainingSize experiment.design.conditions then none
          else some .conditions
        else some .methodNotDeclared
      else some .notInterpreted
    else some (.decays experiment.decays.length d)
  else some (.rates experiment.rates.length r)

theorem designationFailure_eq_none (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord) :
    designationFailure des experiment = none ↔ des.DeclarationAgrees experiment := by
  unfold designationFailure ImportDesignation.DeclarationAgrees
  by_cases h1 : experiment.rates.map declaredCoordinateIdentity = des.declaredRates
  · rw [if_pos h1]
    by_cases h2 : experiment.decays.map declaredCoordinateIdentity = des.declaredDecays
    · rw [if_pos h2]
      by_cases h3 : des.base.Interpreted
      · rw [if_pos h3]
        by_cases h4 : des.base.Declares experiment.method experiment.convention
        · rw [if_pos h4]
          by_cases h5 : des.base.MatchesConditions e.trainingSize experiment.design.conditions
          · rw [if_pos h5]
            exact ⟨fun _ => ⟨h1, h2, h3, h4, h5⟩, fun _ => rfl⟩
          · rw [if_neg h5]
            exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2 h5⟩
        · rw [if_neg h4]
          exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.1 h4⟩
      · rw [if_neg h3]
        exact ⟨(fun h => by cases h), fun h => absurd h.2.2.1 h3⟩
    · rw [if_neg h2]
      exact ⟨(fun h => by cases h), fun h => absurd h.2.1 h2⟩
  · rw [if_neg h1]
    exact ⟨(fun h => by cases h), fun h => absurd h.1 h1⟩

/-- The first failing conjunct of `observedFreshChecks`. -/
def freshFailure (doc : EmpiricalV2.ObservedRecord) (e : EmpiricalV2.Expected) (index : ℕ)
    (segment : EmpiricalV2.SegmentRecord) (context : EmpiricalV2.ContextRecord) :
    Option FreshFailure :=
  if doc.expected = e.document then
    if doc.purpose = e.purpose then
      if segment.ordinal = index then
        if segment.start = .fresh then
          if segment.restore = .notApplicable .freshSegment then
            if contextTagsApplicable context = true then
              if contextSitesCorrect context = true then none
              else some .contextSites
            else some .contextTags
          else some .restore
        else some .notFresh
      else some (.ordinal segment.ordinal)
    else some .purpose
  else some .expectedReference

theorem freshFailure_eq_none (doc : EmpiricalV2.ObservedRecord) (e : EmpiricalV2.Expected)
    (index : ℕ) (segment : EmpiricalV2.SegmentRecord) (context : EmpiricalV2.ContextRecord) :
    freshFailure doc e index segment context = none ↔
      observedFreshChecks doc e index segment context := by
  unfold freshFailure observedFreshChecks
  by_cases h1 : doc.expected = e.document
  · rw [if_pos h1]
    by_cases h2 : doc.purpose = e.purpose
    · rw [if_pos h2]
      by_cases h3 : segment.ordinal = index
      · rw [if_pos h3]
        by_cases h4 : segment.start = .fresh
        · rw [if_pos h4]
          by_cases h5 : segment.restore = .notApplicable .freshSegment
          · rw [if_pos h5]
            by_cases h6 : contextTagsApplicable context = true
            · rw [if_pos h6]
              by_cases h7 : contextSitesCorrect context = true
              · rw [if_pos h7]
                exact ⟨fun _ => ⟨h1, h2, h3, h4, h5, h6, h7⟩, fun _ => rfl⟩
              · rw [if_neg h7]
                exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2.2.2 h7⟩
            · rw [if_neg h6]
              exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2.2.1 h6⟩
          · rw [if_neg h5]
            exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2.1 h5⟩
        · rw [if_neg h4]
          exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.1 h4⟩
      · rw [if_neg h3]
        exact ⟨(fun h => by cases h), fun h => absurd h.2.2.1 h3⟩
    · rw [if_neg h2]
      exact ⟨(fun h => by cases h), fun h => absurd h.2.1 h2⟩
  · rw [if_neg h1]
    exact ⟨(fun h => by cases h), fun h => absurd h.1 h1⟩

/-- The first failing part of `observedOptionsAgree`. -/
def optionFailure (des : ImportDesignation C σ ρ m e r d) (key : EmpiricalV2.RunKey)
    (context : EmpiricalV2.ContextRecord) : Option OptionFailure :=
  if ha : key.rate < r then
    if hb : key.decay < d then
      match des.seedOf key.seed with
      | none => some .seedUndesignated
      | some seed =>
          if ObservedOptions.agrees context.options
              (des.options (⟨key.rate, ha⟩, ⟨key.decay, hb⟩) seed) = true then
            if optionWord context "LR" = some (des.loading.rate ⟨key.rate, ha⟩).word then
              if optionWord context "weightDecay" =
                  some (des.loading.decay ⟨key.decay, hb⟩).word then none
              else some .decayWord
            else some .rateWord
          else some .modeledOptions
    else some (.decayOutsideGrid d)
  else some (.rateOutsideGrid r)

theorem optionFailure_eq_none (des : ImportDesignation C σ ρ m e r d)
    (key : EmpiricalV2.RunKey) (context : EmpiricalV2.ContextRecord) :
    optionFailure des key context = none ↔ observedOptionsAgree des key context = true := by
  unfold optionFailure observedOptionsAgree
  by_cases ha : key.rate < r
  · by_cases hb : key.decay < d
    · simp only [dif_pos ha, dif_pos hb]
      cases des.seedOf key.seed with
      | none => simp
      | some seed =>
          by_cases h1 : ObservedOptions.agrees context.options
              (des.options (⟨key.rate, ha⟩, ⟨key.decay, hb⟩) seed) = true
          · by_cases h2 : optionWord context "LR" = some (des.loading.rate ⟨key.rate, ha⟩).word
            · by_cases h3 : optionWord context "weightDecay" =
                  some (des.loading.decay ⟨key.decay, hb⟩).word
              · simp [h1, h2, h3]
              · simp [h1, h2, h3]
            · simp [h1, h2]
          · simp [h1]
    · simp [dif_pos ha, dif_neg hb]
  · simp [dif_neg ha]

/-- The first failing conjunct of `ImportDesignation.Agrees`. -/
def dataFailure (des : ImportDesignation C σ ρ m e r d) : Option DataFailure :=
  if EmpiricalV2.EvaluationChecks e des.context.input.evaluation then
    if des.base.batchSize = e.trainingBatchSize then
      if des.base.batchSize = e.conditionBatchSize then
        if e.evaluationCrops = (if des.base.tenCrop then 10 else 1) then
          if des.loading.Separated then
            if des.loading.StrictlyChecked then none
            else some .notStrictlyChecked
          else some .notSeparated
        else some .crops
      else some .conditionBatchSize
    else some .trainingBatchSize
  else some .evaluation

theorem dataFailure_eq_none (des : ImportDesignation C σ ρ m e r d) :
    dataFailure des = none ↔ des.Agrees := by
  unfold dataFailure ImportDesignation.Agrees
  by_cases h1 : EmpiricalV2.EvaluationChecks e des.context.input.evaluation
  · rw [if_pos h1]
    by_cases h2 : des.base.batchSize = e.trainingBatchSize
    · rw [if_pos h2]
      by_cases h3 : des.base.batchSize = e.conditionBatchSize
      · rw [if_pos h3]
        by_cases h4 : e.evaluationCrops = (if des.base.tenCrop then 10 else 1)
        · rw [if_pos h4]
          by_cases h5 : des.loading.Separated
          · rw [if_pos h5]
            by_cases h6 : des.loading.StrictlyChecked
            · rw [if_pos h6]
              exact ⟨fun _ => ⟨h1, h2, h3, h4, h5, h6⟩, fun _ => rfl⟩
            · rw [if_neg h6]
              exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2.2 h6⟩
          · rw [if_neg h5]
            exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.2.1 h5⟩
        · rw [if_neg h4]
          exact ⟨(fun h => by cases h), fun h => absurd h.2.2.2.1 h4⟩
      · rw [if_neg h3]
        exact ⟨(fun h => by cases h), fun h => absurd h.2.2.1 h3⟩
    · rw [if_neg h2]
      exact ⟨(fun h => by cases h), fun h => absurd h.2.1 h2⟩
  · rw [if_neg h1]
    exact ⟨(fun h => by cases h), fun h => absurd h.1 h1⟩

/-! ## Declaration stage -/

/-- `readImportDeclaration` reporting its first failing check. -/
def readImportDeclarationE (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) : Except DeclarationError ImportDeclaration :=
  match readValidExpectedBytesE expectedBytes with
  | .error failure => .error (.expectedBytes failure)
  | .ok declared =>
      if declared.project e.document key.experiment = some e then
        match declared.findExperiment key.experiment with
        | none => .error (.experimentLookup key.experiment)
        | some experiment =>
            match readObservedBytesE observedBytes with
            | .error failure => .error (.observedBytes failure)
            | .ok observed =>
                match matchRunSegmentE observed experiment key segment with
                | .error failure => .error (.runSegment key segment failure)
                | .ok matched =>
                    match domainFailure declared.experiments observed with
                    | some failure => .error (.domain failure)
                    | none =>
                        match designationFailure des experiment with
                        | some failure => .error (.designation key.experiment failure)
                        | none => .ok ⟨declared, experiment, observed, matched.context⟩
      else
        .error (.projection key.experiment
          (projectionFailure declared e.document key.experiment))

/-- Erasing the failure gives the existing declaration import, including its record. -/
theorem readImportDeclarationE_toOption (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) :
    (readImportDeclarationE e des expectedBytes observedBytes key segment).toOption =
      readImportDeclaration e des expectedBytes observedBytes key segment := by
  unfold readImportDeclarationE readImportDeclaration
  simp only [← readValidExpectedBytesE_toOption, ← readObservedBytesE_toOption,
    ← matchRunSegmentE_toOption]
  cases readValidExpectedBytesE expectedBytes with
  | error failure => rfl
  | ok declared =>
      simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some]
      by_cases hp : declared.project e.document key.experiment = some e
      · rw [if_pos hp, if_pos hp]
        cases declared.findExperiment key.experiment with
        | none => rfl
        | some experiment =>
            simp only [Option.bind_some]
            cases readObservedBytesE observedBytes with
            | error failure => rfl
            | ok observed =>
                simp only [Except.toOption, Option.bind_some]
                cases matchRunSegmentE observed experiment key segment with
                | error failure => rfl
                | ok matched =>
                    simp only [Except.toOption, Option.bind_some]
                    cases hd : domainFailure declared.experiments observed with
                    | some failure =>
                        have hn : ¬ (expectedDomain declared.experiments observed ∧
                            des.DeclarationAgrees experiment) := fun h => by
                          rw [(domainFailure_eq_none _ _).mpr h.1] at hd
                          cases hd
                        rw [if_neg hn]
                        try rfl
                    | none =>
                        cases ha : designationFailure des experiment with
                        | some failure =>
                            have hn : ¬ (expectedDomain declared.experiments observed ∧
                                des.DeclarationAgrees experiment) := fun h => by
                              rw [(designationFailure_eq_none _ _).mpr h.2] at ha
                              cases ha
                            rw [if_neg hn]
                            try rfl
                        | none =>
                            rw [if_pos (And.intro ((domainFailure_eq_none _ _).mp hd)
                              ((designationFailure_eq_none _ _).mp ha))]
                            try rfl
      · rw [if_neg hp, if_neg hp]
        try rfl

theorem readImportDeclarationE_ok (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (out : ImportDeclaration) :
    readImportDeclarationE e des expectedBytes observedBytes key segment = .ok out ↔
      readImportDeclaration e des expectedBytes observedBytes key segment = some out := by
  rw [← readImportDeclarationE_toOption, except_toOption_eq_some]

/-- A projection failure is reported exactly when the Expected bytes give a valid declaration
whose projection of the key's experiment is not the designated subrecord. The reported
classification is that of the same projection and lookup. -/
theorem readImportDeclarationE_projection (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (experiment : String)
    (failure : ProjectionFailure) :
    readImportDeclarationE e des expectedBytes observedBytes key segment =
        .error (.projection experiment failure) ↔
      ∃ declared, readValidExpectedBytes expectedBytes = some declared ∧
        declared.project e.document key.experiment ≠ some e ∧ experiment = key.experiment ∧
        failure = projectionFailure declared e.document key.experiment := by
  rw [← readValidExpectedBytesE_toOption]
  constructor
  · intro h
    unfold readImportDeclarationE at h
    cases hd : readValidExpectedBytesE expectedBytes with
    | error f =>
        rw [hd] at h
        cases h
    | ok declared =>
        rw [hd] at h
        dsimp only at h
        by_cases hp : declared.project e.document key.experiment = some e
        · exfalso
          rw [if_pos hp] at h
          cases hx : declared.findExperiment key.experiment with
          | none =>
              rw [hx] at h
              cases h
          | some found =>
              rw [hx] at h
              dsimp only at h
              cases ho : readObservedBytesE observedBytes with
              | error f =>
                  rw [ho] at h
                  cases h
              | ok observed =>
                  rw [ho] at h
                  dsimp only at h
                  cases hm : matchRunSegmentE observed found key segment with
                  | error f =>
                      rw [hm] at h
                      cases h
                  | ok matched =>
                      rw [hm] at h
                      dsimp only at h
                      cases hdom : domainFailure declared.experiments observed with
                      | some f =>
                          rw [hdom] at h
                          cases h
                      | none =>
                          rw [hdom] at h
                          dsimp only at h
                          cases hdes : designationFailure des found with
                          | some f =>
                              rw [hdes] at h
                              cases h
                          | none =>
                              rw [hdes] at h
                              cases h
        · rw [if_neg hp] at h
          cases h
          exact ⟨declared, (by first | rfl | (rw [hd]; rfl)), hp, rfl, rfl⟩
  · rintro ⟨declared, hd, hp, rfl, rfl⟩
    have hd' : readValidExpectedBytesE expectedBytes = .ok declared :=
      (except_toOption_eq_some _ _).mp hd
    unfold readImportDeclarationE
    simp only [hd', if_neg hp]

/-- After a successful projection, the experiment lookup cannot fail: the projection already
found the experiment. -/
theorem readImportDeclarationE_ne_experimentLookup (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (experiment : String) :
    readImportDeclarationE e des expectedBytes observedBytes key segment ≠
      .error (.experimentLookup experiment) := by
  intro h
  unfold readImportDeclarationE at h
  cases hd : readValidExpectedBytesE expectedBytes with
  | error f =>
      rw [hd] at h
      cases h
  | ok declared =>
      rw [hd] at h
      dsimp only at h
      by_cases hp : declared.project e.document key.experiment = some e
      · rw [if_pos hp] at h
        obtain ⟨-, found, _, hx, -⟩ := ExpectedRecord.project_fields hp
        rw [hx] at h
        dsimp only at h
        cases ho : readObservedBytesE observedBytes with
        | error f =>
            rw [ho] at h
            cases h
        | ok observed =>
            rw [ho] at h
            dsimp only at h
            cases hm : matchRunSegmentE observed found key segment with
            | error f =>
                rw [hm] at h
                cases h
            | ok matched =>
                rw [hm] at h
                dsimp only at h
                cases hdom : domainFailure declared.experiments observed with
                | some f =>
                    rw [hdom] at h
                    cases h
                | none =>
                    rw [hdom] at h
                    dsimp only at h
                    cases hdes : designationFailure des found with
                    | some f =>
                        rw [hdes] at h
                        cases h
                    | none =>
                        rw [hdes] at h
                        cases h
      · rw [if_neg hp] at h
        cases h

/-! ## Rank-source stage -/

/-- The checks of `readDeclaredRankSource` after the declaration, reporting the first failing
check. -/
def rankSourceE (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (declared : ImportDeclaration) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (positions : List ℕ) : Except RankSourceError DeclaredRankSource :=
  match declared.observed.segmentContext key segment with
  | none => .error (.segmentContext key segment)
  | some (_, episode, context) =>
      match freshFailure declared.observed e segment episode context with
      | some failure => .error (.fresh key segment context.id failure)
      | none =>
          match optionFailure des key context with
          | some failure => .error (.observedOptions key segment context.id failure)
          | none =>
              match dataFailure des with
              | some failure => .error (.designationData failure)
              | none =>
                  match selectObservedRun declared.observed key segment positions with
                  | none => .error (.captureSelection key segment positions)
                  | some selected =>
                      if selected.captures.length =
                          declared.experiment.design.checkpoints.length then
                        .ok ⟨declared, selected⟩
                      else
                        .error (.checkpointCount key segment selected.captures.length
                          declared.experiment.design.checkpoints.length)

/-- `readDeclaredRankSource` reporting its first failing check. -/
def readDeclaredRankSourceE (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (positions : List ℕ) : Except DeclaredSourceError DeclaredRankSource :=
  match readImportDeclarationE e des expectedBytes observedBytes key segment with
  | .error error => .error (.declaration error)
  | .ok declared =>
      (rankSourceE e des declared key segment positions).mapError DeclaredSourceError.source

/-- Erasing the failure gives the existing rank-source import, including its record. -/
theorem readDeclaredRankSourceE_toOption (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) :
    (readDeclaredRankSourceE e des expectedBytes observedBytes key segment positions).toOption =
      readDeclaredRankSource e des expectedBytes observedBytes key segment positions := by
  unfold readDeclaredRankSourceE readDeclaredRankSource
  simp only [← readImportDeclarationE_toOption]
  cases readImportDeclarationE e des expectedBytes observedBytes key segment with
  | error error => rfl
  | ok declared =>
      simp only [Except.toOption, Option.bind_eq_bind, Option.bind_some, toOption_mapError]
      unfold rankSourceE
      cases declared.observed.segmentContext key segment with
      | none => rfl
      | some found =>
          obtain ⟨run, episode, context⟩ := found
          simp only [Option.bind_some]
          cases hf : freshFailure declared.observed e segment episode context with
          | some failure =>
              have hn : ¬ (observedFreshChecks declared.observed e segment episode context ∧
                  observedOptionsAgree des key context = true ∧ des.Agrees) := fun h => by
                rw [(freshFailure_eq_none _ _ _ _ _).mpr h.1] at hf
                cases hf
              rw [if_neg hn]
              rfl
          | none =>
              cases ho : optionFailure des key context with
              | some failure =>
                  have hn : ¬ (observedFreshChecks declared.observed e segment episode context ∧
                      observedOptionsAgree des key context = true ∧ des.Agrees) := fun h => by
                    rw [(optionFailure_eq_none _ _ _).mpr h.2.1] at ho
                    cases ho
                  rw [if_neg hn]
                  rfl
              | none =>
                  cases ha : dataFailure des with
                  | some failure =>
                      have hn : ¬ (observedFreshChecks declared.observed e segment episode
                          context ∧ observedOptionsAgree des key context = true ∧ des.Agrees) :=
                        fun h => by
                          rw [(dataFailure_eq_none _).mpr h.2.2] at ha
                          cases ha
                      rw [if_neg hn]
                      rfl
                  | none =>
                      rw [if_pos (And.intro ((freshFailure_eq_none _ _ _ _ _).mp hf)
                        (And.intro ((optionFailure_eq_none _ _ _).mp ho)
                          ((dataFailure_eq_none _).mp ha)))]
                      cases selectObservedRun declared.observed key segment positions with
                      | none => rfl
                      | some selected =>
                          simp only [Option.bind_some]
                          by_cases hc : selected.captures.length =
                              declared.experiment.design.checkpoints.length
                          · rw [if_pos hc, if_pos hc]
                            rfl
                          · rw [if_neg hc, if_neg hc]
                            rfl

theorem readDeclaredRankSourceE_ok (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (out : DeclaredRankSource) :
    readDeclaredRankSourceE e des expectedBytes observedBytes key segment positions = .ok out ↔
      readDeclaredRankSource e des expectedBytes observedBytes key segment positions =
        some out := by
  rw [← readDeclaredRankSourceE_toOption, except_toOption_eq_some]

/-- A declaration-stage failure is reported exactly when the declaration import reports it. -/
theorem readDeclaredRankSourceE_declaration (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (error : DeclarationError) :
    readDeclaredRankSourceE e des expectedBytes observedBytes key segment positions =
        .error (.declaration error) ↔
      readImportDeclarationE e des expectedBytes observedBytes key segment = .error error := by
  unfold readDeclaredRankSourceE
  cases readImportDeclarationE e des expectedBytes observedBytes key segment with
  | error failure =>
      show Except.error (DeclaredSourceError.declaration failure) = _ ↔ _
      constructor
      · intro h
        cases h
        rfl
      · intro h
        cases h
        rfl
  | ok declared =>
      show (rankSourceE e des declared key segment positions).mapError
        DeclaredSourceError.source = _ ↔ _
      constructor
      · intro h
        cases hr : rankSourceE e des declared key segment positions with
        | error failure =>
            rw [hr] at h
            cases h
        | ok source =>
            rw [hr] at h
            cases h
      · intro h
        cases h

/-- A rank-source failure is reported exactly when the declaration is accepted and the
remaining checks report it. -/
theorem readDeclaredRankSourceE_source (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (error : RankSourceError) :
    readDeclaredRankSourceE e des expectedBytes observedBytes key segment positions =
        .error (.source error) ↔
      ∃ declared,
        readImportDeclaration e des expectedBytes observedBytes key segment = some declared ∧
        rankSourceE e des declared key segment positions = .error error := by
  rw [← readImportDeclarationE_toOption]
  unfold readDeclaredRankSourceE
  cases readImportDeclarationE e des expectedBytes observedBytes key segment with
  | error failure =>
      show Except.error (DeclaredSourceError.declaration failure) = _ ↔ _
      constructor
      · intro h
        cases h
      · rintro ⟨declared, h, -⟩
        cases h
  | ok declared =>
      show (rankSourceE e des declared key segment positions).mapError
        DeclaredSourceError.source = _ ↔ _
      constructor
      · intro h
        refine ⟨declared, rfl, ?_⟩
        cases hr : rankSourceE e des declared key segment positions with
        | error failure =>
            rw [hr] at h
            cases h
            rfl
        | ok source =>
            rw [hr] at h
            cases h
      · rintro ⟨declared', h, hr⟩
        cases h
        rw [hr]
        rfl

/-- An observed-option failure is reported exactly when the segment's context resolves, the
fresh-run checks hold, and `optionFailure` reports that failure for the context. -/
theorem rankSourceE_observedOptions (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (declared : ImportDeclaration)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (contextId : String)
    (failure : OptionFailure) :
    rankSourceE e des declared key segment positions =
        .error (.observedOptions key segment contextId failure) ↔
      ∃ run episode context,
        declared.observed.segmentContext key segment = some (run, episode, context) ∧
        observedFreshChecks declared.observed e segment episode context ∧
        optionFailure des key context = some failure ∧ context.id = contextId := by
  constructor
  · intro h
    unfold rankSourceE at h
    cases hs : declared.observed.segmentContext key segment with
    | none =>
        rw [hs] at h
        cases h
    | some found =>
        obtain ⟨run, episode, context⟩ := found
        rw [hs] at h
        dsimp only at h
        cases hf : freshFailure declared.observed e segment episode context with
        | some fresh =>
            rw [hf] at h
            cases h
        | none =>
            rw [hf] at h
            dsimp only at h
            cases ho : optionFailure des key context with
            | some found =>
                rw [ho] at h
                cases h
                exact ⟨run, episode, context, (by first | rfl | exact hs),
                  (freshFailure_eq_none _ _ _ _ _).mp hf, ho, rfl⟩
            | none =>
                rw [ho] at h
                dsimp only at h
                cases ha : dataFailure des with
                | some found =>
                    rw [ha] at h
                    cases h
                | none =>
                    rw [ha] at h
                    dsimp only at h
                    cases hsel : selectObservedRun declared.observed key segment positions with
                    | none =>
                        rw [hsel] at h
                        cases h
                    | some selected =>
                        rw [hsel] at h
                        dsimp only at h
                        by_cases hc : selected.captures.length =
                            declared.experiment.design.checkpoints.length
                        · rw [if_pos hc] at h
                          cases h
                        · rw [if_neg hc] at h
                          cases h
  · rintro ⟨run, episode, context, hs, hfresh, hfailure, hid⟩
    unfold rankSourceE
    simp only [hs, (freshFailure_eq_none _ _ _ _ _).mpr hfresh, hfailure, hid]

/-- A checkpoint-count failure is reported exactly when every earlier check passes, the
selection succeeds, and its number of captures differs from the number of declared
checkpoints; both numbers are reported. -/
theorem rankSourceE_checkpointCount (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (declared : ImportDeclaration)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ) (selected count : ℕ) :
    rankSourceE e des declared key segment positions =
        .error (.checkpointCount key segment selected count) ↔
      ∃ run episode context captures,
        declared.observed.segmentContext key segment = some (run, episode, context) ∧
        observedFreshChecks declared.observed e segment episode context ∧
        observedOptionsAgree des key context = true ∧ des.Agrees ∧
        selectObservedRun declared.observed key segment positions = some captures ∧
        captures.captures.length = selected ∧
        declared.experiment.design.checkpoints.length = count ∧ selected ≠ count := by
  constructor
  · intro h
    unfold rankSourceE at h
    cases hs : declared.observed.segmentContext key segment with
    | none =>
        rw [hs] at h
        cases h
    | some found =>
        obtain ⟨run, episode, context⟩ := found
        rw [hs] at h
        dsimp only at h
        cases hf : freshFailure declared.observed e segment episode context with
        | some fresh =>
            rw [hf] at h
            cases h
        | none =>
            rw [hf] at h
            dsimp only at h
            cases ho : optionFailure des key context with
            | some found =>
                rw [ho] at h
                cases h
            | none =>
                rw [ho] at h
                dsimp only at h
                cases ha : dataFailure des with
                | some found =>
                    rw [ha] at h
                    cases h
                | none =>
                    rw [ha] at h
                    dsimp only at h
                    cases hsel : selectObservedRun declared.observed key segment positions with
                    | none =>
                        rw [hsel] at h
                        cases h
                    | some captures =>
                        rw [hsel] at h
                        dsimp only at h
                        by_cases hc : captures.captures.length =
                            declared.experiment.design.checkpoints.length
                        · rw [if_pos hc] at h
                          cases h
                        · rw [if_neg hc] at h
                          cases h
                          exact ⟨run, episode, context, captures, (by first | rfl | exact hs),
                            (freshFailure_eq_none _ _ _ _ _).mp hf,
                            (optionFailure_eq_none _ _ _).mp ho, (dataFailure_eq_none _).mp ha,
                            (by first | rfl | exact hsel), rfl, rfl, hc⟩
  · rintro ⟨run, episode, context, captures, hs, hfresh, hoptions, hagrees, hsel, hselected,
      hcount, hne⟩
    have hc : ¬ captures.captures.length = declared.experiment.design.checkpoints.length := by
      rw [hselected, hcount]
      exact hne
    unfold rankSourceE
    simp only [hs, (freshFailure_eq_none _ _ _ _ _).mpr hfresh,
      (optionFailure_eq_none _ _ _).mpr hoptions, (dataFailure_eq_none _).mpr hagrees, hsel,
      if_neg hc]
    rw [hselected, hcount]

/-! ## Reduction after successful document decoding -/

/-- The declaration checks on already decoded records. The decoding equalities below are
required before this computation can replace a byte-input import. -/
def declarationFromRecordsE (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (declared : ExpectedRecord)
    (observed : EmpiricalV2.ObservedRecord) (key : EmpiricalV2.RunKey) (segment : ℕ) :
    Except DeclarationError ImportDeclaration :=
  if declared.project e.document key.experiment = some e then
    match declared.findExperiment key.experiment with
    | none => .error (.experimentLookup key.experiment)
    | some experiment =>
        match matchRunSegmentE observed experiment key segment with
        | .error failure => .error (.runSegment key segment failure)
        | .ok matched =>
            match domainFailure declared.experiments observed with
            | some failure => .error (.domain failure)
            | none =>
                match designationFailure des experiment with
                | some failure => .error (.designation key.experiment failure)
                | none => .ok ⟨declared, experiment, observed, matched.context⟩
  else .error (.projection key.experiment
    (projectionFailure declared e.document key.experiment))

theorem readImportDeclarationE_of_records (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (key : EmpiricalV2.RunKey) (segment : ℕ)
    {expectedBytes observedBytes : List UInt8} {declared : ExpectedRecord}
    {observed : EmpiricalV2.ObservedRecord}
    (he : readValidExpectedBytesE expectedBytes = .ok declared)
    (ho : readObservedBytesE observedBytes = .ok observed) :
    readImportDeclarationE e des expectedBytes observedBytes key segment =
      declarationFromRecordsE e des declared observed key segment := by
  unfold readImportDeclarationE declarationFromRecordsE
  rw [he]
  dsimp only
  split_ifs with hp
  · cases hf : declared.findExperiment key.experiment with
    | none => rfl
    | some experiment => rw [ho]
  · rfl

/-- The same rank-source checks after both document readers have succeeded. -/
def rankSourceFromRecordsE (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (declared : ExpectedRecord)
    (observed : EmpiricalV2.ObservedRecord) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (positions : List ℕ) : Except DeclaredSourceError DeclaredRankSource :=
  match declarationFromRecordsE e des declared observed key segment with
  | .error error => .error (.declaration error)
  | .ok declaration =>
      (rankSourceE e des declaration key segment positions).mapError DeclaredSourceError.source

theorem readDeclaredRankSourceE_of_records (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (positions : List ℕ) {expectedBytes observedBytes : List UInt8}
    {declared : ExpectedRecord} {observed : EmpiricalV2.ObservedRecord}
    (he : readValidExpectedBytesE expectedBytes = .ok declared)
    (ho : readObservedBytesE observedBytes = .ok observed) :
    readDeclaredRankSourceE e des expectedBytes observedBytes key segment positions =
      rankSourceFromRecordsE e des declared observed key segment positions := by
  unfold readDeclaredRankSourceE rankSourceFromRecordsE
  rw [readImportDeclarationE_of_records e des key segment he ho]

end AdamW.Execution
