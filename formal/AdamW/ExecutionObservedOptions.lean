import AdamW.ExecutionProgram
import AdamW.EmpiricalV2Records

/-!
# Checking designated options against observed option fields

Every field of `Execution.Options` is checked against the uniquely named value
observed at `options_after_parse`. Missing, duplicate, nil, unknown and other-site
observations reject. Numerical values are exact rational interpretations of
finite binary64 words, not the nominal decimal inputs. Exact word identity for
grid coordinates is an additional check at the run importer.

The five booleans converted by opts.lua are read as booleans. The four switches
left as strings are compared as in their consumers: LRdec is false exactly for
the string "false"; the three Shake-Shake switches are true exactly for "true".
Non-string switch values are outside this reader's domain. This module checks
an observed table, not the option parser, document association or execution.
-/

namespace AdamW.Execution.ObservedOptions

open EmpiricalV2

/-- Exactly one field must have the requested name. -/
def observation? (fields : List Field) (name : String) : Option (EmpiricalV2.Observation LuaValue) :=
  match fields.filter (fun f => f.name == name) with
  | [f] => some f.observation
  | _ => none

/-- Successful lookup identifies the unique original field, with its complete
observation unchanged. -/
theorem observation?_fields {fields : List Field} {name : String}
    {raw : EmpiricalV2.Observation LuaValue} (h : observation? fields name = some raw) :
    ∃ f, fields.filter (fun f => f.name == name) = [f] ∧ f.observation = raw := by
  unfold observation? at h
  cases hs : fields.filter (fun f => f.name == name) with
  | nil => simp [hs] at h
  | cons f rest =>
      cases rest with
      | nil => exact ⟨f, rfl, Option.some.inj (by simpa [hs] using h)⟩
      | cons g rest => simp [hs] at h

def value? (fields : List Field) (name : String) : Option LuaValue := do
  let raw ← observation? fields name
  raw.atSite .options_after_parse

theorem value?_observed {fields : List Field} {name : String} {v : LuaValue}
    (h : value? fields name = some v) :
    observation? fields name = some (.observed .options_after_parse v) := by
  unfold value? at h
  obtain ⟨raw, hr, hv⟩ := Option.bind_eq_some_iff.mp h
  rw [(EmpiricalV2.Observation.atSite_eq_some _ _ _).mp hv] at hr
  exact hr

/-- A numerical value or a source-level comparison consumed from an option. -/
inductive Requirement where
  | number (value : ℚ)
  | text (value : String)
  | boolean (value : Bool)
  | stringTest (token : String) (equal : Bool)
  deriving DecidableEq, Repr

def Requirement.accepts : Requirement → LuaValue → Bool
  | .number q, .number word => decide (BinaryFloat.toRat word = some q)
  | .text s, .string t => s == t
  | .boolean b, .boolean c => b == c
  | .stringTest s b, .string t => (t == s) == b
  | _, _ => false

/-- One successful check retains the observed value, rather than replacing it
with the expected value when reading fails. -/
def check (fields : List Field) (name : String) (r : Requirement) : Bool :=
  match value? fields name with
  | some v => r.accepts v
  | none => false

theorem check_value {fields : List Field} {name : String} {r : Requirement}
    (h : check fields name r = true) :
    ∃ v, value? fields name = some v ∧ r.accepts v = true := by
  unfold check at h
  cases hv : value? fields name with
  | none => simp [hv] at h
  | some v => exact ⟨v, rfl, by simpa [hv] using h⟩

def datasetName : Dataset → String
  | .imagenet => "imagenet" | .cifar10 => "cifar10"
  | .cifar100 => "cifar100" | .imagenet32 => "imagenet32"

def precisionName : Precision → String
  | .single => "single" | .double => "double" | .half => "half"

def cudnnName : CudnnMode → String
  | .fastest => "fastest" | .default => "default" | .deterministic => "deterministic"

/-- The complete projection of source option values consumed by `Options`.
Path-valued data/gen/save options designate artifacts separately. -/
def requirements (o : Options) : List (String × Requirement) :=
  [("algorithmType", .text o.algorithm.optionName),
   ("LR", .number o.learningRate), ("weightDecay", .number o.weightDecay),
   ("momentum", .number o.momentum), ("LRdec", .stringTest "false" (!o.annealing)),
   ("Te", .number o.initialPeriod), ("Tmult", .number o.periodMultiplier),
   ("epochNumber", .number o.startEpoch), ("nEpochs", .number o.finalEpoch),
   ("batchSize", .number o.batchSize), ("manualSeed", .number o.seed),
   ("lrShape", .text (if o.lrShape = .cosine then "cosine" else "multistep")),
   ("nCycles", .number o.nCycles), ("dataset", .text (datasetName o.dataset)),
   ("netType", .text o.netType), ("depth", .number o.depth),
   ("widenFactor", .number o.widenFactor), ("shortcutType", .text o.shortcutType),
   ("forwardShake", .stringTest "true" o.forwardShake),
   ("backwardShake", .stringTest "true" o.backwardShake),
   ("shakeImage", .stringTest "true" o.shakeImage), ("tenCrop", .boolean o.tenCrop),
   ("nThreads", .number o.nThreads), ("nClasses", .number o.nClasses),
   ("cudnn", .text (cudnnName o.cudnn)), ("precision", .text (precisionName o.precision)),
   ("nGPU", .number o.nGPU),
   ("backend", .text (if o.backend = .cudnn then "cudnn" else "cunn")),
   ("testOnly", .boolean o.testOnly), ("resume", .text o.resume),
   ("retrain", .text o.retrain), ("optnet", .boolean o.optnet),
   ("shareGradInput", .boolean o.shareGradInput),
   ("resetClassifier", .boolean o.resetClassifier), ("irun", .number o.runIndex)]

def agrees (fields : List Field) (o : Options) : Bool :=
  (requirements o).all fun (name, r) => check fields name r

/-- Successful matching checks each consumed field at the required observation
site, including every numeric and categorical execution option. -/
theorem matches_field {fields : List Field} {o : Options} {name : String} {r : Requirement}
    (h : agrees fields o = true) (hm : (name, r) ∈ requirements o) :
    ∃ v, observation? fields name = some (.observed .options_after_parse v) ∧
      r.accepts v = true := by
  have hc : check fields name r = true := (List.all_eq_true.mp h) _ hm
  obtain ⟨v, hv, hr⟩ := check_value hc
  exact ⟨v, value?_observed hv, hr⟩

theorem matches_number {fields : List Field} {o : Options} {name : String} {q : ℚ}
    (h : agrees fields o = true) (hm : (name, Requirement.number q) ∈ requirements o) :
    ∃ word, observation? fields name = some (.observed .options_after_parse (.number word)) ∧
      BinaryFloat.toRat word = some q := by
  obtain ⟨v, hv, hr⟩ := matches_field h hm
  cases v with
  | boolean _ => simp [Requirement.accepts] at hr
  | string _ => simp [Requirement.accepts] at hr
  | number word => exact ⟨word, hv, of_decide_eq_true hr⟩

theorem matches_rate {fields : List Field} {o : Options} (h : agrees fields o = true) :
    ∃ word, observation? fields "LR" = some (.observed .options_after_parse (.number word)) ∧
      BinaryFloat.toRat word = some o.learningRate :=
  matches_number h (by simp [requirements])

theorem matches_decay {fields : List Field} {o : Options} (h : agrees fields o = true) :
    ∃ word, observation? fields "weightDecay" =
        some (.observed .options_after_parse (.number word)) ∧
      BinaryFloat.toRat word = some o.weightDecay :=
  matches_number h (by simp [requirements])

theorem matches_seed {fields : List Field} {o : Options} (h : agrees fields o = true) :
    ∃ word, observation? fields "manualSeed" =
        some (.observed .options_after_parse (.number word)) ∧
      BinaryFloat.toRat word = some (o.seed : ℚ) :=
  matches_number h (by simp [requirements])

end AdamW.Execution.ObservedOptions
