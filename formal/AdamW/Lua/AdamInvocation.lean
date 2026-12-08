import AdamW.Lua.Invocation
import AdamW.Lua.Defaults

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

def adamEnvironment : InvocationEnvironment :=
  ⟨[], [("math", .mathLib), ("torch", .torchLib)]⟩

def adamTrainerArguments : List Value := [.builtin .callback, .tensorRef 0, .tableRef 0]

theorem enter_adam_three (environment : InvocationEnvironment) (caller : Store n)
    (opfunc x config : Value) :
    enterFunction environment adamFunction [opfunc, x, config] caller =
      { caller with locals := [("state", .nil), ("config", config), ("x", x),
        ("opfunc", opfunc)] :: (environment.captured ++ [environment.globals]) } := rfl

theorem enter_adam_four (environment : InvocationEnvironment) (caller : Store n)
    (opfunc x config state : Value) :
    enterFunction environment adamFunction [opfunc, x, config, state] caller =
      { caller with locals := [("state", state), ("config", config), ("x", x),
        ("opfunc", opfunc)] :: (environment.captured ++ [environment.globals]) } := rfl

theorem trainer_missing_state (caller : Store n) :
    lookupLocal (enterFunction adamEnvironment adamFunction adamTrainerArguments caller).locals
      "state" = .nil := rfl

/-- A swapped parsed header changes the bindings; it is not silently repaired. -/
theorem swapped_header_changes_x (caller : Store n) :
    lookupLocal (enterFunction adamEnvironment
      { adamFunction with params := ["x", "opfunc", "config", "state"] }
      adamTrainerArguments caller).locals "x" = .builtin .callback := rfl

structure RawAdamFields where
  learningRate : Option Value := none
  learningRateDecay : Option Value := none
  beta1 : Option Value := none
  beta2 : Option Value := none
  epsilon : Option Value := none
  weightDecay : Option Value := none

def trainerRawFields (lr wd : ℝ) : RawAdamFields :=
  { learningRate := some (.number lr), learningRateDecay := some (.number 0),
    weightDecay := some (.number wd) }

/-- Extra configuration data are retained. This constructor describes fresh
optimizer buffers, not an arbitrary resumed or partially initialized table. -/
def freshAdamFields (raw : RawAdamFields) (kind : ℝ) (decayCurrent : Option Value)
    (extra : Key → Value) : Key → Value
  | .name "learningRate" => raw.learningRate.getD .nil
  | .name "learningRateDecay" => raw.learningRateDecay.getD .nil
  | .name "beta1" => raw.beta1.getD .nil
  | .name "beta2" => raw.beta2.getD .nil
  | .name "epsilon" => raw.epsilon.getD .nil
  | .name "weightDecay" => raw.weightDecay.getD .nil
  | .name "weightDecaycurrent" => decayCurrent.getD .nil
  | .name "adam_type" => .number kind
  | .name "t" | .name "m" | .name "v" | .name "denom" => .nil
  | key => extra key

def freshAdamCaller (raw : RawAdamFields) (kind : ℝ) (decayCurrent : Option Value)
    (extra : Key → Value) (param : Vec n) (callerLocals : List (List (String × Value))) : Store n where
  locals := callerLocals
  tables := fun ref key => if ref = 0 then freshAdamFields raw kind decayCurrent extra key else .nil
  nextTable := 1
  tensors := fun ref => if ref = 0 then ⟨true, some param⟩ else ⟨false, none⟩
  nextTensor := 1

def freshAdamEntry (raw : RawAdamFields) (kind : ℝ) (decayCurrent : Option Value)
    (extra : Key → Value) (param : Vec n) (callerLocals : List (List (String × Value))) : Store n :=
  enterFunction adamEnvironment adamFunction adamTrainerArguments
    (freshAdamCaller raw kind decayCurrent extra param callerLocals)

def defaultedValue (raw : Option Value) (fallback : ℝ) : Value :=
  let v := raw.getD .nil
  if v.truthy then v else .number fallback

theorem selectDefault_eq_defaultedValue (raw : Option Value) (literal : String) (q : ℚ)
    (hq : decimal literal = some q) :
    selectDefault (raw.getD .nil) literal = some (defaultedValue raw (q : ℝ)) := by
  simp [selectDefault, defaultedValue, hq]
  split <;> rfl

def adamAliasStore (entry : Store n) : Store n :=
  bindLocals entry ["config", "state"] [.tableRef 0, .tableRef 0]

def adamDefaultsStore (raw : RawAdamFields) (entry : Store n) : Store n :=
  bindLocals (adamAliasStore entry) ["lr", "lrd", "beta1", "beta2", "epsilon", "wd"]
    [defaultedValue raw.learningRate (1 / 1000), defaultedValue raw.learningRateDecay 0,
      defaultedValue raw.beta1 (9 / 10), defaultedValue raw.beta2 (999 / 1000),
      defaultedValue raw.epsilon (1 / 100000000), defaultedValue raw.weightDecay 0]

def trainerAdamConfig (lr wd : ℝ) : AdamConfig :=
  ⟨lr, 9 / 10, 999 / 1000, 1 / 100000000, wd⟩

theorem trainer_defaults_locals (lr wd : ℝ) (entry : Store n) :
    adamDefaultsStore (trainerRawFields lr wd) entry =
      bindLocals (adamAliasStore entry) ["lr", "lrd", "beta1", "beta2", "epsilon", "wd"]
        [.number lr, .number 0, .number (9 / 10), .number (999 / 1000),
          .number (1 / 100000000), .number wd] := rfl

end AdamW.Lua
