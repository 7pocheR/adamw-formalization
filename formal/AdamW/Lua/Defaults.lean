import AdamW.Lua.Adam

/-! Lua truthiness and exact source-decimal defaults. The numeric decoder is
a domain check, not a replacement for the value-producing `or` expression. -/

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

def selectDefault (raw : Value) (literal : String) : Option Value :=
  if raw.truthy then some raw else (decimal literal).map (fun q => .number (q : ℝ))

def numericDefault (raw : Option Value) (literal : String) : Option ℝ := do
  let .number r ← selectDefault (raw.getD .nil) literal | none
  pure r

@[simp] theorem selectDefault_nil (literal : String) :
    selectDefault .nil literal = (decimal literal).map (fun q => .number (q : ℝ)) := by
  cases h : decimal literal <;> simp [selectDefault, Value.truthy, h]

@[simp] theorem selectDefault_false (literal : String) :
    selectDefault (.boolean false) literal =
      (decimal literal).map (fun q => .number (q : ℝ)) := by
  cases h : decimal literal <;> simp [selectDefault, Value.truthy, h]

@[simp] theorem selectDefault_number (r : ℝ) (literal : String) :
    selectDefault (.number r) literal = some (.number r) := rfl

@[simp] theorem numericDefault_number (r : ℝ) (literal : String) :
    numericDefault (some (.number r)) literal = some r := rfl

@[simp] theorem numericDefault_true (literal : String) :
    numericDefault (some (.boolean true)) literal = none := rfl

@[simp] theorem decimal_learningRate : decimal "0.001" = some (1 / 1000) := by decide +kernel
@[simp] theorem decimal_beta1 : decimal "0.9" = some (9 / 10) := by decide +kernel
@[simp] theorem decimal_beta2 : decimal "0.999" = some (999 / 1000) := by decide +kernel
@[simp] theorem decimal_epsilon : decimal "1e-8" = some (1 / 100000000) := by decide +kernel

theorem numericDefault_absent_beta1 : numericDefault none "0.9" = some (9 / 10) := by
  simp [numericDefault]

theorem numericDefault_false_epsilon :
    numericDefault (some (.boolean false)) "1e-8" = some (1 / 100000000) := by
  simp [numericDefault]

/-- The original mutable expression evaluator realizes selection without any
heap effect. The hypotheses describe input storage and are not an assumption
about the selected value. -/
theorem eval_field_default (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (configName key literal : String) (ref : Nat) (raw : Value)
    (hl : lookupLocal s.locals configName = .tableRef ref)
    (hr : ref < s.nextTable) (hf : s.tables ref (.name key) = raw) :
    eval callback (fuel + 4)
      (.binary .orElse (.field (.name configName) key) (.number literal)) s =
      (selectDefault raw literal).map (fun v => ([v], s)) := by
  cases ht : raw.truthy <;>
    simp [eval, hl, getField, hr, hf, firstValue, selectDefault, ht]
  cases decimal literal <;> rfl

theorem exec_default_binding (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (name key literal : String) (ref : Nat) (raw selected : Value)
    (hl : lookupLocal s.locals "config" = .tableRef ref)
    (hr : ref < s.nextTable) (hf : s.tables ref (.name key) = raw)
    (hs : selectDefault raw literal = some selected) :
    execStmt callback (fuel + 6)
      (.localBind [name] [.binary .orElse (.field (.name "config") key) (.number literal)]) s =
      some (.next, bindLocal s name selected) := by
  simp only [execStmt, evalList]
  rw [eval_field_default callback fuel s "config" key literal ref raw hl hr hf, hs]
  simp [bindLocals, firstValue]

end AdamW.Lua
