import AdamW.ExecutionImportObserved
import AdamW.EmpiricalV2ExpectedDecode

/-!
# Import from a decoded declaration and observation

Both documents are decoded from supplied bytes. The declaration is checked in
its entirety, its projected data record must be the import designation's record,
and every declared run and checkpoint occurs exactly once in the observation.
The selected segment's options are matched to its declared cell. Nominal values,
supplied tokens and loaded words of every axis position agree with the designation;
the method, convention and modeled conditions are checked separately.

The output is the existing observation import, unchanged, with the additional
requirement that all its epoch labels equal the declared checkpoint epochs in
order. This is a partial import: fresh, interpreted runs with one checkpoint per
configured epoch, including both rank and loss observations. It is not the full
version-2 diagnostic procedure or a rank-only import. Attachment/status rules,
update histories, seed-generator interpretation, artifact-content resolution,
training-data association and actual execution remain separate obligations.
In particular the Expected reference supplied in the designation is not computed
from these bytes here; matching reference strings does not authenticate contents.
-/

namespace AdamW.Execution

open EmpiricalV2 EmpiricalV2.Decode

variable {C σ ρ : Type*} {m r d : ℕ} {e : EmpiricalV2.Expected}

/-- The nominal, token and machine word are compared separately. Rational
equality alone would erase a negative-zero word or a changed supplied token. -/
def declaredCoordinateIdentity (c : LoadedCoordinate) : ℚ × String × Scalar :=
  (c.declared.nominal, c.declared.token, c.declared.expected)

def ImportDesignation.declaredRates (des : ImportDesignation C σ ρ m e r d) :
    List (ℚ × String × Scalar) :=
  List.ofFn fun i => (des.grid.learningRate i, (des.loading.rate i).token.text,
    (des.loading.rate i).word)

def ImportDesignation.declaredDecays (des : ImportDesignation C σ ρ m e r d) :
    List (ℚ × String × Scalar) :=
  List.ofFn fun i => (des.grid.decay i, (des.loading.decay i).token.text,
    (des.loading.decay i).word)

def ImportDesignation.DeclarationAgrees (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord) : Prop :=
  experiment.rates.map declaredCoordinateIdentity = des.declaredRates ∧
  experiment.decays.map declaredCoordinateIdentity = des.declaredDecays ∧
  des.base.Interpreted ∧ des.base.Declares experiment.method experiment.convention ∧
  des.base.MatchesConditions e.trainingSize experiment.design.conditions

instance (des : ImportDesignation C σ ρ m e r d) (experiment : ExperimentRecord) :
    Decidable (des.DeclarationAgrees experiment) := by
  unfold ImportDesignation.DeclarationAgrees
  infer_instance

theorem ImportDesignation.declaration_sizes (des : ImportDesignation C σ ρ m e r d)
    (experiment : ExperimentRecord) (h : des.DeclarationAgrees experiment) :
    experiment.rates.length = r ∧ experiment.decays.length = d := by
  have hr := congrArg List.length h.1
  have hd := congrArg List.length h.2.1
  exact ⟨by simpa [ImportDesignation.declaredRates] using hr,
    by simpa [ImportDesignation.declaredDecays] using hd⟩

/-- Original records retained by the declaration check, including unused records. -/
structure ImportDeclaration where
  expected : ExpectedRecord
  experiment : ExperimentRecord
  observed : ObservedRecord
  context : ContextRecord
  deriving DecidableEq, Repr

def readImportDeclaration (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey) (segment : ℕ) :
    Option ImportDeclaration := do
  let declared ← readValidExpectedBytes expectedBytes
  if declared.project e.document key.experiment = some e then
    let experiment ← declared.findExperiment key.experiment
    let observed ← readObservedBytes observedBytes
    let matched ← matchRunSegment observed experiment key segment
    if expectedDomain declared.experiments observed ∧ des.DeclarationAgrees experiment then
      some ⟨declared, experiment, observed, matched.context⟩
    else none
  else none

def ImportDeclarationFields (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (out : ImportDeclaration) : Prop :=
  readValidExpectedBytes expectedBytes = some out.expected ∧
  out.expected.project e.document key.experiment = some e ∧
  out.expected.findExperiment key.experiment = some out.experiment ∧
  readObservedBytes observedBytes = some out.observed ∧
  expectedDomain out.expected.experiments out.observed ∧
  des.DeclarationAgrees out.experiment ∧
  ∃ matched, matchRunSegment out.observed out.experiment key segment = some matched ∧
    out.context = matched.context

/-- Exact acceptance conditions, with no independent assumption that decoding
or expected/observed association succeeded. -/
theorem readImportDeclaration_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey) (segment : ℕ)
    (out : ImportDeclaration) :
    readImportDeclaration e des expectedBytes observedBytes key segment = some out ↔
      ImportDeclarationFields e des expectedBytes observedBytes key segment out := by
  constructor
  · intro h
    unfold readImportDeclaration at h
    obtain ⟨declared, hd, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with hp
    · obtain ⟨experiment, he, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨observed, ho, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨matched, hm, h⟩ := Option.bind_eq_some_iff.mp h
      split_ifs at h with checks
      · cases Option.some.inj h
        exact ⟨hd, hp, he, ho, checks.1, checks.2, matched, hm, rfl⟩
  · rintro ⟨hd, hp, he, ho, hdomain, hagree, matched, hm, hcontext⟩
    simp only [readImportDeclaration, hd, Option.bind_eq_bind, Option.bind_some,
      hp, ite_true, he, ho, hm, hdomain, hagree, and_self]
    rw [← hcontext]

theorem readImportDeclaration_geometry {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ}
    {out : ImportDeclaration}
    (h : readImportDeclaration e des expectedBytes observedBytes key segment = some out) :
    ExpectedGeometry e := by
  have hf := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp h
  have hb := ((readValidExpectedBytes_eq_some _ _).mp hf.1).1
  obtain ⟨tree, ht, hr⟩ := Option.bind_eq_some_iff.mp hb
  exact out.expected.project_geometry hr hf.2.1

/-- The declared seed identifier and axis indices select a real declared run,
and the matching context is an actual member of the same Observed document. -/
theorem readImportDeclaration_run {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey} {segment : ℕ}
    {out : ImportDeclaration}
    (h : readImportDeclaration e des expectedBytes observedBytes key segment = some out) :
    key ∈ out.experiment.runKeys ∧ out.context ∈ out.observed.contexts := by
  have hf := (readImportDeclaration_eq_some _ _ _ _ _ _ _).mp h
  obtain ⟨matched, hm, hc⟩ := hf.2.2.2.2.2.2
  obtain ⟨run, episode, _, _, hcell, hcontext, _⟩ := matchRunSegment_fields hm
  exact ⟨readDeclaredRunCell_in_domain hcell,
    hc.symm ▸ (uniqueBy_member hcontext).1⟩

def importDeclared (e : EmpiricalV2.Expected) (des : ImportDesignation C σ ρ m e r d)
    (expectedBytes observedBytes : List UInt8) (key : EmpiricalV2.RunKey)
    (segment : ℕ) (positions : List ℕ) : Option (ImportedRun e.evaluationSize e.classes) := do
  let declared ← readImportDeclaration e des expectedBytes observedBytes key segment
  let out ← importObserved e des observedBytes key segment positions
  if out.keyed.observation.checkpoints.map Prod.fst =
      declared.experiment.design.checkpoints.map CheckpointRecord.epoch then
    some out
  else none

/-- Import adds checks without editing, rounding, dropping or reconstructing
the observation supplied to the existing downstream quantities. -/
theorem importDeclared_eq_some (e : EmpiricalV2.Expected)
    (des : ImportDesignation C σ ρ m e r d) (expectedBytes observedBytes : List UInt8)
    (key : EmpiricalV2.RunKey) (segment : ℕ) (positions : List ℕ)
    (out : ImportedRun e.evaluationSize e.classes) :
    importDeclared e des expectedBytes observedBytes key segment positions = some out ↔
      ∃ declared, readImportDeclaration e des expectedBytes observedBytes key segment = some declared ∧
        importObserved e des observedBytes key segment positions = some out ∧
        out.keyed.observation.checkpoints.map Prod.fst =
          declared.experiment.design.checkpoints.map CheckpointRecord.epoch := by
  constructor
  · intro h
    unfold importDeclared at h
    obtain ⟨declared, hd, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨candidate, ho, h⟩ := Option.bind_eq_some_iff.mp h
    split_ifs at h with epochs
    · cases Option.some.inj h
      exact ⟨declared, hd, ho, epochs⟩
  · rintro ⟨declared, hd, ho, epochs⟩
    simp [importDeclared, hd, ho, epochs]

theorem importDeclared_preserves {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ} {out : ImportedRun e.evaluationSize e.classes}
    (h : importDeclared e des expectedBytes observedBytes key segment positions = some out) :
    importObserved e des observedBytes key segment positions = some out := by
  obtain ⟨_, _, ho, _⟩ := (importDeclared_eq_some _ _ _ _ _ _ _ _).mp h
  exact ho

theorem importDeclared_none_of_observation {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ}
    (h : importObserved e des observedBytes key segment positions = none) :
    importDeclared e des expectedBytes observedBytes key segment positions = none := by
  cases hd : readImportDeclaration e des expectedBytes observedBytes key segment <;>
    simp [importDeclared, hd, h]

theorem importDeclared_none_of_declaration {des : ImportDesignation C σ ρ m e r d}
    {expectedBytes observedBytes : List UInt8} {key : EmpiricalV2.RunKey}
    {segment : ℕ} {positions : List ℕ}
    (h : readImportDeclaration e des expectedBytes observedBytes key segment = none) :
    importDeclared e des expectedBytes observedBytes key segment positions = none := by
  simp [importDeclared, h]

end AdamW.Execution
