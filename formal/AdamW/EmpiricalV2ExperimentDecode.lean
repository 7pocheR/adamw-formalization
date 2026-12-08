import AdamW.EmpiricalV2DesignDecode
import AdamW.EmpiricalV2ExpectedOptions

/-!
# The declared experiment and its local consistency conditions

The closed-object reader retains every Experiment member, with the existing
coordinate, training, seed, design and option readers. Coordinate records keep
nominals, tokens and machine words separately. No array is sorted or deduplicated.
Attachment dependencies and training/design consistency are checked without
adding dependencies or replacing inconsistent values.

These are successful-domain and field-preservation results, not the complete
document validator. Cross-document reference resolution, failure pointers,
observed-run association and execution remain separate. A loaded grid requires
injective rational axes; collisions do not make the original declaration
disappear. Method and convention tags are declarations, not executed branches.
-/

namespace AdamW.EmpiricalV2

open ExperimentDesign

inductive Attachment where
  | scores | crops | loss | nativeScoring | updates | nativeSelection | snapshots | randomness
  deriving DecidableEq, Repr

structure ExperimentRecord where
  id : String
  evaluation : String
  training : TrainingRecord
  method : Method
  convention : CoefficientConvention
  rates : List LoadedCoordinate
  decays : List LoadedCoordinate
  seeds : List SeedRecord
  design : DesignRecord
  attachments : List Attachment
  expectedOptions : List NamedExpectation
  deriving DecidableEq, Repr

namespace Decode

open EmpiricalWire

def methodText : Method → String
  | .adam => "adam"
  | .adamw => "adamw"
  | .adamwr => "adamwr"
  | .sgd => "sgd"
  | .sgdw => "sgdw"
  | .sgdwr => "sgdwr"

def readMethod : V → Option Method :=
  readEnum [.adam, .adamw, .adamwr, .sgd, .sgdw, .sgdwr] methodText

theorem readMethod_eq_some (v : V) (m : Method) :
    readMethod v = some m ↔ v = .string (methodText m) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases m <;> decide +kernel

def conventionText : CoefficientConvention → String
  | .l2 => "l2"
  | .rawDecay => "rawDecay"
  | .normalizedDecay => "normalizedDecay"

def readConvention : V → Option CoefficientConvention :=
  readEnum [.l2, .rawDecay, .normalizedDecay] conventionText

theorem readConvention_eq_some (v : V) (c : CoefficientConvention) :
    readConvention v = some c ↔ v = .string (conventionText c) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases c <;> decide +kernel

def attachmentText : Attachment → String
  | .scores => "scores"
  | .crops => "crops"
  | .loss => "loss"
  | .nativeScoring => "nativeScoring"
  | .updates => "updates"
  | .nativeSelection => "nativeSelection"
  | .snapshots => "snapshots"
  | .randomness => "randomness"

def readAttachment : V → Option Attachment :=
  readEnum [.scores, .crops, .loss, .nativeScoring, .updates, .nativeSelection,
    .snapshots, .randomness] attachmentText

theorem readAttachment_eq_some (v : V) (a : Attachment) :
    readAttachment v = some a ↔ v = .string (attachmentText a) := by
  constructor
  · exact readEnum_preserves _ _ _ _
  · rintro rfl
    cases a <;> decide +kernel

def AttachmentsValid (as : List Attachment) : Prop :=
  KeysStrict (as.map attachmentText) ∧
    (.crops ∈ as → .scores ∈ as) ∧
    (.updates ∈ as → .loss ∈ as) ∧
    (.nativeSelection ∈ as → .nativeScoring ∈ as)

instance (as : List Attachment) : Decidable (AttachmentsValid as) := by
  unfold AttachmentsValid
  infer_instance

def experimentKeys : List String :=
  ["attachments", "convention", "decays", "design", "evaluation", "expectedOptions",
    "id", "method", "rates", "seeds", "training"]

theorem experimentKeys_strict : KeysStrict experimentKeys := by decide +kernel

def readExperimentRecord (v : V) : Option ExperimentRecord := do
  let members ← closedObject experimentKeys v
  let attachments ← memberRead members "attachments" (readArray readAttachment)
  let convention ← memberRead members "convention" readConvention
  let decays ← memberRead members "decays" readLoadedAxis
  let design ← memberRead members "design" readDesignRecord
  let evaluation ← memberRead members "evaluation" readID
  let expectedOptions ← memberRead members "expectedOptions" readExpectedOptions
  let ident ← memberRead members "id" readID
  let method ← memberRead members "method" readMethod
  let rates ← memberRead members "rates" readLoadedAxis
  let seeds ← memberRead members "seeds" readSeedRecords
  let training ← memberRead members "training" readTrainingRecord
  some ⟨ident, evaluation, training, method, convention, rates, decays,
    seeds, design, attachments, expectedOptions⟩

def ExperimentFields (v : V) (e : ExperimentRecord) : Prop :=
  ∃ members, v = .object members ∧ members.map Prod.fst = experimentKeys ∧
    canonical v = true ∧
    memberRead members "attachments" (readArray readAttachment) = some e.attachments ∧
    memberRead members "convention" readConvention = some e.convention ∧
    memberRead members "decays" readLoadedAxis = some e.decays ∧
    memberRead members "design" readDesignRecord = some e.design ∧
    memberRead members "evaluation" readID = some e.evaluation ∧
    memberRead members "expectedOptions" readExpectedOptions = some e.expectedOptions ∧
    memberRead members "id" readID = some e.id ∧
    memberRead members "method" readMethod = some e.method ∧
    memberRead members "rates" readLoadedAxis = some e.rates ∧
    memberRead members "seeds" readSeedRecords = some e.seeds ∧
    memberRead members "training" readTrainingRecord = some e.training

theorem readExperimentRecord_eq_some (v : V) (e : ExperimentRecord) :
    readExperimentRecord v = some e ↔ ExperimentFields v e := by
  constructor
  · intro h
    unfold readExperimentRecord at h
    obtain ⟨members, hm, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a0, h0, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a1, h1, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a2, h2, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a3, h3, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a4, h4, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a5, h5, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a6, h6, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a7, h7, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a8, h8, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a9, h9, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a10, h10, h⟩ := Option.bind_eq_some_iff.mp h
    cases Option.some.inj h
    obtain ⟨hv, hk, hc⟩ := (closedObject_eq_some _ _ _).mp hm
    exact ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  · rintro ⟨members, hv, hk, hc, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    have hm := (closedObject_eq_some _ _ _).mpr ⟨hv, hk, hc⟩
    simp only [readExperimentRecord, Option.bind_eq_bind, hm, Option.bind_some,
      h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Every original child value is available with its exact successful reader,
including arrays whose positions must be retained by downstream consumers. -/
theorem readExperimentRecord_original (v : V) (e : ExperimentRecord)
    (h : readExperimentRecord v = some e) :
    (∃ x, field? v "attachments" = some x ∧ readArray readAttachment x = some e.attachments) ∧
    (field? v "convention" = some (.string (conventionText e.convention))) ∧
    (∃ x, field? v "decays" = some x ∧ readLoadedAxis x = some e.decays) ∧
    (∃ x, field? v "design" = some x ∧ readDesignRecord x = some e.design) ∧
    (field? v "evaluation" = some (.string e.evaluation) ∧ IDText e.evaluation) ∧
    (∃ x, field? v "expectedOptions" = some x ∧ readExpectedOptions x = some e.expectedOptions) ∧
    (field? v "id" = some (.string e.id) ∧ IDText e.id) ∧
    (field? v "method" = some (.string (methodText e.method))) ∧
    (∃ x, field? v "rates" = some x ∧ readLoadedAxis x = some e.rates) ∧
    (∃ x, field? v "seeds" = some x ∧ readSeedRecords x = some e.seeds) ∧
    (∃ x, field? v "training" = some x ∧ readTrainingRecord x = some e.training) := by
  obtain ⟨members, hv, _, _, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ :=
    (readExperimentRecord_eq_some _ _).mp h
  obtain ⟨xc, hxc, hc⟩ := fieldsRead hv h1
  obtain ⟨xm, hxm, hm⟩ := fieldsRead hv h7
  exact ⟨fieldsRead hv h0, hxc.trans (congrArg some ((readConvention_eq_some _ _).mp hc)),
    fieldsRead hv h2, fieldsRead hv h3, (idMember_iff hv _ _).mp h4,
    fieldsRead hv h5, (idMember_iff hv _ _).mp h6,
    hxm.trans (congrArg some ((readMethod_eq_some _ _).mp hm)),
    fieldsRead hv h8, fieldsRead hv h9, fieldsRead hv h10⟩

/-- Local consistency only. Grid collisions are a later projection failure,
and evaluation ID resolution requires the enclosing Expected document. -/
def ExperimentValid (e : ExperimentRecord) : Prop :=
  SeedsValid e.seeds ∧ DesignValid e.design ∧ AttachmentsValid e.attachments ∧
    e.training.size = e.design.conditions.trainingExamples ∧
    e.training.batchSize = e.design.conditions.batchSize

instance (e : ExperimentRecord) : Decidable (ExperimentValid e) := by
  unfold ExperimentValid
  infer_instance

def readValidExperimentRecord (v : V) : Option ExperimentRecord :=
  keep ExperimentValid (readExperimentRecord v)

theorem readValidExperimentRecord_eq_some (v : V) (e : ExperimentRecord) :
    readValidExperimentRecord v = some e ↔
      readExperimentRecord v = some e ∧ ExperimentValid e :=
  keep_eq_some _ _ _

/-- The selected cell refers to original positions, not a reordered grid. -/
def experimentCellOptionsMatch (e : ExperimentRecord)
    (rate : Fin e.rates.length) (decay : Fin e.decays.length) (options : List Field) : Bool :=
  gridOptionsMatch options (e.rates.get rate).declared.expected
    (e.decays.get decay).declared.expected e.expectedOptions

def experimentGrid (e : ExperimentRecord) :
    Option (ExperimentComparisons.ParameterGrid e.rates.length e.decays.length) :=
  makeLoadedGrid e.rates e.decays

theorem experimentGrid_exists_iff (e : ExperimentRecord) :
    (∃ grid, experimentGrid e = some grid) ↔ AxisUnique e.rates ∧ AxisUnique e.decays :=
  makeLoadedGrid_exists_iff _ _

theorem experimentGrid_preserves (e : ExperimentRecord)
    (grid : ExperimentComparisons.ParameterGrid e.rates.length e.decays.length)
    (h : experimentGrid e = some grid) :
    (∀ i, grid.learningRate i = (e.rates.get i).loaded) ∧
      (∀ i, grid.decay i = (e.decays.get i).loaded) := by
  obtain ⟨hr, hd⟩ := makeLoadedGrid_preserves _ _ _ h
  exact ⟨fun i => congrFun hr i, fun i => congrFun hd i⟩

theorem experimentGrid_collisions (e : ExperimentRecord)
    (h : coordinateCollisions e.rates ≠ ∅ ∨ coordinateCollisions e.decays ≠ ∅) :
    experimentGrid e = none := makeLoadedGrid_collision_rejected _ _ h

theorem readLoadedAxis_values {v : V} {cs : List LoadedCoordinate}
    (h : readLoadedAxis v = some cs) (i : Fin cs.length) :
    BinaryFloat.toRat (cs.get i).declared.expected = some (cs.get i).loaded := by
  obtain ⟨xs, rfl, _⟩ := (readLoadedAxis_eq_some _ _).mp h
  have hp := readLoadedAxis_positions _ _ h
  exact ((readLoadedCoordinate_eq_some _ _).mp (hp.2 i.val (by omega) i.isLt)).2

/-- The Expected experiment, the supplied observed options and the comparison
grid agree at the same original cell. This does not authenticate those options. -/
theorem experimentCell_values {v : V} {e : ExperimentRecord}
    (he : readExperimentRecord v = some e)
    (grid : ExperimentComparisons.ParameterGrid e.rates.length e.decays.length)
    (hg : experimentGrid e = some grid)
    (rate : Fin e.rates.length) (decay : Fin e.decays.length) (options : List Field)
    (hm : experimentCellOptionsMatch e rate decay options = true) :
    (∃ w, lookupOption options "LR" = some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (grid.learningRate rate)) ∧
    (∃ w, lookupOption options "weightDecay" = some (.observed .options_after_parse (.number w)) ∧
      BinaryFloat.toRat w = some (grid.decay decay)) := by
  obtain ⟨_, _, ⟨dv, _, hd⟩, _, _, _, _, _, ⟨rv, _, hr⟩, _⟩ :=
    readExperimentRecord_original _ _ he
  have hv := experimentGrid_preserves e grid hg
  have ho := (gridOptionsMatch_iff _ _ _ _).mp hm
  refine ⟨⟨(e.rates.get rate).declared.expected, ho.1, ?_⟩,
    ⟨(e.decays.get decay).declared.expected, ho.2.1, ?_⟩⟩
  · simpa only [hv.1 rate] using readLoadedAxis_values hr rate
  · simpa only [hv.2 decay] using readLoadedAxis_values hd decay

/-- A valid experiment supplies exactly its declared training conditions and
requested dependencies. No implicit attachment is added. -/
theorem validExperiment_consistency (v : V) (e : ExperimentRecord)
    (h : readValidExperimentRecord v = some e) :
    e.training.size = e.design.conditions.trainingExamples ∧
    e.training.batchSize = e.design.conditions.batchSize ∧
    (.crops ∈ e.attachments → .scores ∈ e.attachments) ∧
    (.updates ∈ e.attachments → .loss ∈ e.attachments) ∧
    (.nativeSelection ∈ e.attachments → .nativeScoring ∈ e.attachments) := by
  obtain ⟨_, _, ha, hs, hb⟩ := ((readValidExperimentRecord_eq_some _ _).mp h).2
  exact ⟨hs, hb, ha.2.1, ha.2.2.1, ha.2.2.2⟩

end Decode
end AdamW.EmpiricalV2
