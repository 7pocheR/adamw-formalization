import AdamW.Lua.DefaultBindings
import AdamW.Lua.SGDSource

/-! UNCOMPILED source candidate: execution of the twelve transcribed SGD entry
statements only. No complete-source acceptance or native execution is asserted. -/

noncomputable section
namespace AdamW.Lua.SGDEntry

variable {n : Nat}

def choose (raw fallback : Value) : Value :=
  if raw.truthy then raw else fallback

@[simp] theorem choose_nil (v : Value) : choose .nil v = v := rfl
@[simp] theorem choose_false (v : Value) : choose (.boolean false) v = v := rfl
@[simp] theorem choose_number (a : ℝ) (v : Value) :
    choose (.number a) v = .number a := rfl
@[simp] theorem choose_true (v : Value) :
    choose (.boolean true) v = .boolean true := rfl

def aliasStatements : List Stmt := [
  .localBind ["config"] [.binary .orElse (.name "config") (.table [])],
  .localBind ["state"] [.binary .orElse (.name "state") (.name "config")]]

def numericBindings : List DefaultBinding := [
  ⟨"lr", "learningRate", "1e-3", 1 / 1000⟩,
  ⟨"lrd", "learningRateDecay", "0", 0⟩,
  ⟨"wd", "weightDecay", "0", 0⟩,
  ⟨"mom", "momentum", "0", 0⟩]

def tailStatements : List Stmt := [
  .localBind ["damp"]
    [.binary .orElse (.field (.name "config") "dampening") (.name "mom")],
  .localBind ["nesterov"]
    [.binary .orElse (.field (.name "config") "nesterov") (.boolean false)],
  .localBind ["lrs"] [.field (.name "config") "learningRates"],
  .localBind ["wds"] [.field (.name "config") "weightDecays"],
  .assignField (.name "state") "evalCounter"
    (.binary .orElse (.field (.name "state") "evalCounter") (.number "0")),
  .localBind ["nevals"] [.field (.name "state") "evalCounter"]]

def statements : List Stmt :=
  aliasStatements ++ (numericBindings.map DefaultBinding.statement ++ tailStatements)

/-- A supplied continuation is not a transcription of the unsupported suffix. -/
def functionWithSuffix (suffix : List Stmt) : Function :=
  ⟨["optim", "sgd"], ["opfunc", "x", "config", "state"], statements ++ suffix⟩

theorem statements_length : statements.length = 12 := rfl

@[simp] theorem decimal_rate : decimal "1e-3" = some (1 / 1000) := by
  decide +kernel

@[simp] theorem decimal_zero : decimal "0" = some 0 := by
  decide +kernel

theorem numericBindings_literals : ∀ b ∈ numericBindings,
    decimal b.literal = some b.rational := by
  intro b hb
  simp [numericBindings] at hb
  rcases hb with h | h | h | h <;> subst b <;> simp

theorem numericBindings_names : ∀ b ∈ numericBindings, b.name ≠ "config" := by
  intro b hb
  simp [numericBindings] at hb
  rcases hb with h | h | h | h <;> subst b <;> decide

def aliases (s : Store n) (config state : Nat) : Store n :=
  bindLocals s ["config", "state"] [.tableRef config, .tableRef state]

def numericStore (s : Store n) (config : Nat) : Store n :=
  bindLocals s (numericBindings.map DefaultBinding.name)
    (numericBindings.map (fun b => b.value (fun key => s.tables config (.name key))))

def tailBindings (s : Store n) (config : Nat) : Store n :=
  bindLocals s ["damp", "nesterov", "lrs", "wds"]
    [choose (s.tables config (.name "dampening")) (lookupLocal s.locals "mom"),
     choose (s.tables config (.name "nesterov")) (.boolean false),
     s.tables config (.name "learningRates"), s.tables config (.name "weightDecays")]

def counterValue (s : Store n) (state : Nat) : Value :=
  choose (s.tables state (.name "evalCounter")) (.number 0)

def counterWrite (s : Store n) (state : Nat) : Store n :=
  { s with tables := (_root_.Function.update s.tables state
      (_root_.Function.update (s.tables state) (.name "evalCounter") (counterValue s state))) }

def tailStore (s : Store n) (config state : Nat) : Store n :=
  bindLocal (counterWrite (tailBindings s config) state) "nevals" (counterValue s state)

def result (s : Store n) (config state : Nat) : Store n :=
  tailStore (numericStore (aliases s config state) config) config state

attribute [local simp] local_shadowing lookup_bindLocal_other

@[simp] theorem bindLocal_tables (s : Store n) (name : String) (v : Value) :
    (bindLocal s name v).tables = s.tables := rfl

@[simp] theorem bindLocal_nextTable (s : Store n) (name : String) (v : Value) :
    (bindLocal s name v).nextTable = s.nextTable := rfl

private theorem tableRef_truthy (ref : Nat) : Value.truthy (.tableRef ref) = true := rfl

/-- These alias lemmas execute syntax, rather than postulate alias equations. -/
theorem exec_aliases_tables (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c r : Nat)
    (hc : lookupLocal s.locals "config" = .tableRef c)
    (hr : lookupLocal s.locals "state" = .tableRef r) :
    exec cb (fuel + 8) aliasStatements s = some (.next, aliases s c r) := by
  simp [aliasStatements, exec, execStmt, evalList, eval, firstValue,
    hc, hr, tableRef_truthy, aliases, bindLocals]

theorem exec_aliases_shared (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c : Nat)
    (hc : lookupLocal s.locals "config" = .tableRef c)
    (hr : (lookupLocal s.locals "state").truthy = false) :
    exec cb (fuel + 8) aliasStatements s = some (.next, aliases s c c) := by
  simp [aliasStatements, exec, execStmt, evalList, eval, firstValue,
    hc, hr, tableRef_truthy, aliases, bindLocals]

theorem exec_aliases_allocated_config (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (r : Nat)
    (hc : (lookupLocal s.locals "config").truthy = false)
    (hr : lookupLocal s.locals "state" = .tableRef r) :
    exec cb (fuel + 8) aliasStatements s =
      some (.next, aliases (allocTable s []).2 s.nextTable r) := by
  simp [aliasStatements, exec, execStmt, evalList, eval, firstValue,
    hc, hr, tableRef_truthy, aliases, bindLocals, allocTable]

theorem exec_aliases_allocated_shared (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n)
    (hc : (lookupLocal s.locals "config").truthy = false)
    (hr : (lookupLocal s.locals "state").truthy = false) :
    exec cb (fuel + 8) aliasStatements s =
      some (.next, aliases (allocTable s []).2 s.nextTable s.nextTable) := by
  simp [aliasStatements, exec, execStmt, evalList, eval, firstValue,
    hc, hr, tableRef_truthy, aliases, bindLocals, allocTable]

theorem exec_numeric (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c : Nat)
    (hl : lookupLocal s.locals "config" = .tableRef c) (hc : c < s.nextTable) :
    exec cb (fuel + 11) (numericBindings.map DefaultBinding.statement) s =
      some (.next, numericStore s c) := by
  simpa [numericStore, numericBindings] using
    exec_default_bindings cb fuel numericBindings s c hl hc
      numericBindings_literals numericBindings_names

/-- Six actual statements, including the counter write followed by its read.
No numeric hypothesis on the raw counter or Nesterov field is needed. -/
theorem exec_tail (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c r : Nat)
    (hlc : lookupLocal s.locals "config" = .tableRef c)
    (hlr : lookupLocal s.locals "state" = .tableRef r)
    (hc : c < s.nextTable) (hr : r < s.nextTable) :
    exec cb (fuel + 12) tailStatements s = some (.next, tailStore s c r) := by
  cases hd : (s.tables c (.name "dampening")).truthy <;>
    cases hn : (s.tables c (.name "nesterov")).truthy <;>
    cases hk : (s.tables r (.name "evalCounter")).truthy <;>
    simp [tailStatements, exec, execStmt, evalList, eval, firstValue,
      getField, setField, hlc, hlr, hc, hr, hd, hn, hk,
      tailStore, tailBindings, counterWrite, counterValue, choose, bindLocals]

theorem exec_after_aliases (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c r : Nat)
    (hlc : lookupLocal s.locals "config" = .tableRef c)
    (hlr : lookupLocal s.locals "state" = .tableRef r)
    (hc : c < s.nextTable) (hr : r < s.nextTable) :
    exec cb (fuel + 16)
      (numericBindings.map DefaultBinding.statement ++ tailStatements) s =
      some (.next, tailStore (numericStore s c) c r) := by
  have hn := exec_numeric cb (fuel + 5) s c hlc hc
  simp only [Nat.add_assoc] at hn
  rw [exec_append cb _ _ _ _ _ hn]
  change exec cb (fuel + 12) tailStatements (numericStore s c) = _
  apply exec_tail
  · simp [numericStore, numericBindings, bindLocals, firstValue, hlc]
  · simp [numericStore, numericBindings, bindLocals, firstValue, hlr]
  · simpa [numericStore, numericBindings, bindLocals, firstValue] using hc
  · simpa [numericStore, numericBindings, bindLocals, firstValue] using hr

theorem exec_entry_tables (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c r : Nat)
    (hlc : lookupLocal s.locals "config" = .tableRef c)
    (hlr : lookupLocal s.locals "state" = .tableRef r)
    (hc : c < s.nextTable) (hr : r < s.nextTable) :
    exec cb (fuel + 18) statements s = some (.next, result s c r) := by
  have ha := exec_aliases_tables cb (fuel + 10) s c r hlc hlr
  simp only [Nat.add_assoc] at ha
  rw [statements, exec_append cb _ _ _ _ _ ha]
  change exec cb (fuel + 16) _ (aliases s c r) = _
  exact exec_after_aliases cb fuel (aliases s c r) c r
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue])
    (by simpa [aliases, bindLocals, firstValue] using hc)
    (by simpa [aliases, bindLocals, firstValue] using hr)

theorem exec_entry_shared (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c : Nat)
    (hlc : lookupLocal s.locals "config" = .tableRef c)
    (hlr : (lookupLocal s.locals "state").truthy = false) (hc : c < s.nextTable) :
    exec cb (fuel + 18) statements s = some (.next, result s c c) := by
  have ha := exec_aliases_shared cb (fuel + 10) s c hlc hlr
  simp only [Nat.add_assoc] at ha
  rw [statements, exec_append cb _ _ _ _ _ ha]
  change exec cb (fuel + 16) _ (aliases s c c) = _
  exact exec_after_aliases cb fuel (aliases s c c) c c
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue])
    (by simpa [aliases, bindLocals, firstValue] using hc)
    (by simpa [aliases, bindLocals, firstValue] using hc)

theorem exec_entry_allocated_config (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (r : Nat)
    (hlc : (lookupLocal s.locals "config").truthy = false)
    (hlr : lookupLocal s.locals "state" = .tableRef r) (hr : r < s.nextTable) :
    exec cb (fuel + 18) statements s =
      some (.next, result (allocTable s []).2 s.nextTable r) := by
  have ha := exec_aliases_allocated_config cb (fuel + 10) s r hlc hlr
  simp only [Nat.add_assoc] at ha
  rw [statements, exec_append cb _ _ _ _ _ ha]
  change exec cb (fuel + 16) _ (aliases (allocTable s []).2 s.nextTable r) = _
  exact exec_after_aliases cb fuel _ s.nextTable r
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue, allocTable])
    (by simpa [aliases, bindLocals, firstValue, allocTable] using Nat.lt_succ_of_lt hr)

theorem exec_entry_allocated_shared (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n)
    (hlc : (lookupLocal s.locals "config").truthy = false)
    (hlr : (lookupLocal s.locals "state").truthy = false) :
    exec cb (fuel + 18) statements s =
      some (.next, result (allocTable s []).2 s.nextTable s.nextTable) := by
  have ha := exec_aliases_allocated_shared cb (fuel + 10) s hlc hlr
  simp only [Nat.add_assoc] at ha
  rw [statements, exec_append cb _ _ _ _ _ ha]
  change exec cb (fuel + 16) _ (aliases (allocTable s []).2 s.nextTable s.nextTable) = _
  exact exec_after_aliases cb fuel _ s.nextTable s.nextTable
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue])
    (by simp [aliases, bindLocals, firstValue, allocTable])
    (by simp [aliases, bindLocals, firstValue, allocTable])

theorem enter_three (env : InvocationEnvironment) (caller : Store n)
    (suffix : List Stmt) (opfunc x config : Value) :
    enterFunction env (functionWithSuffix suffix) [opfunc, x, config] caller =
      { caller with locals := [("state", .nil), ("config", config),
        ("x", x), ("opfunc", opfunc)] :: (env.captured ++ [env.globals]) } := rfl

theorem enter_four (env : InvocationEnvironment) (caller : Store n)
    (suffix : List Stmt) (opfunc x config state : Value) :
    enterFunction env (functionWithSuffix suffix) [opfunc, x, config, state] caller =
      { caller with locals := [("state", state), ("config", config),
        ("x", x), ("opfunc", opfunc)] :: (env.captured ++ [env.globals]) } := rfl

theorem exec_three_arguments (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (env : InvocationEnvironment) (caller : Store n) (suffix : List Stmt)
    (opfunc x : Value) (c : Nat) (hc : c < caller.nextTable) :
    let entry := enterFunction env (functionWithSuffix suffix) [opfunc, x, .tableRef c] caller
    exec cb (fuel + 18) statements entry = some (.next, result entry c c) := by
  apply exec_entry_shared
  · rfl
  · rfl
  · exact hc

theorem exec_four_arguments (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (env : InvocationEnvironment) (caller : Store n) (suffix : List Stmt)
    (opfunc x : Value) (c r : Nat) (hc : c < caller.nextTable) (hr : r < caller.nextTable) :
    let entry := enterFunction env (functionWithSuffix suffix)
      [opfunc, x, .tableRef c, .tableRef r] caller
    exec cb (fuel + 18) statements entry = some (.next, result entry c r) := by
  apply exec_entry_tables
  · rfl
  · rfl
  · exact hc
  · exact hr

theorem exec_two_arguments (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (env : InvocationEnvironment) (caller : Store n) (suffix : List Stmt)
    (opfunc x : Value) :
    let entry := enterFunction env (functionWithSuffix suffix) [opfunc, x] caller
    exec cb (fuel + 18) statements entry =
      some (.next, result (allocTable entry []).2 caller.nextTable caller.nextTable) := by
  apply exec_entry_allocated_shared
  · rfl
  · rfl

/-- Fuel decreases by exactly the twelve prefix statements, not by a
monotonicity assumption. Suffix success is neither assumed nor concluded. -/
theorem invoke_three_continuation (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (env : InvocationEnvironment) (caller : Store n) (suffix : List Stmt)
    (opfunc x : Value) (c : Nat) (hc : c < caller.nextTable) :
    let entry := enterFunction env (functionWithSuffix suffix) [opfunc, x, .tableRef c] caller
    invokeResolved cb (fuel + 18) env (functionWithSuffix suffix)
        [opfunc, x, .tableRef c] caller =
      (exec cb (fuel + 6) suffix (result entry c c)).map (finishInvocation caller) := by
  dsimp only
  unfold invokeResolved
  change (exec cb (fuel + 18) (statements ++ suffix) _).map _ = _
  rw [exec_append cb _ _ _ _ _
    (exec_three_arguments cb fuel env caller suffix opfunc x c hc)]
  rfl

theorem result_storage (s : Store n) (c r : Nat) :
    (result s c r).tensors = s.tensors ∧
    (result s c r).nextTensor = s.nextTensor ∧
    (result s c r).nextTable = s.nextTable := ⟨rfl, rfl, rfl⟩

theorem result_table_field (s : Store n) (c r q : Nat) (key : Key) :
    (result s c r).tables q key =
      if q = r then
        if key = .name "evalCounter" then counterValue s r else s.tables q key
      else s.tables q key := by
  by_cases hq : q = r <;> by_cases hk : key = .name "evalCounter" <;>
    simp [result, tailStore, tailBindings, numericStore, numericBindings, aliases,
      bindLocals, firstValue, counterWrite, counterValue, hq, hk]

theorem result_counter (s : Store n) (c r : Nat) :
    (result s c r).tables r (.name "evalCounter") = counterValue s r := by
  simp [result_table_field]

theorem result_field_preserved (s : Store n) (c r q : Nat) (key : Key)
    (h : q ≠ r ∨ key ≠ .name "evalCounter") :
    (result s c r).tables q key = s.tables q key := by
  rw [result_table_field]
  rcases h with hq | hk
  · simp [hq]
  · split <;> simp_all

theorem result_readTensor (s : Store n) (c r q : Nat) :
    readTensor (result s c r) q = readTensor s q := rfl

theorem result_locals (s : Store n) (c r : Nat) :
    lookupLocal (result s c r).locals "config" = .tableRef c ∧
    lookupLocal (result s c r).locals "state" = .tableRef r ∧
    lookupLocal (result s c r).locals "lr" =
      choose (s.tables c (.name "learningRate")) (.number ((1 / 1000 : ℚ) : ℝ)) ∧
    lookupLocal (result s c r).locals "lrd" =
      choose (s.tables c (.name "learningRateDecay")) (.number 0) ∧
    lookupLocal (result s c r).locals "wd" =
      choose (s.tables c (.name "weightDecay")) (.number 0) ∧
    lookupLocal (result s c r).locals "mom" =
      choose (s.tables c (.name "momentum")) (.number 0) ∧
    lookupLocal (result s c r).locals "damp" =
      choose (s.tables c (.name "dampening"))
        (choose (s.tables c (.name "momentum")) (.number 0)) ∧
    lookupLocal (result s c r).locals "nesterov" =
      choose (s.tables c (.name "nesterov")) (.boolean false) ∧
    lookupLocal (result s c r).locals "lrs" = s.tables c (.name "learningRates") ∧
    lookupLocal (result s c r).locals "wds" = s.tables c (.name "weightDecays") ∧
    lookupLocal (result s c r).locals "nevals" = counterValue s r := by
  simp [result, tailStore, tailBindings, numericStore, numericBindings,
    DefaultBinding.value, aliases, bindLocals, firstValue, counterWrite, counterValue, choose]

theorem allocated_result_storage (s : Store n) (r : Nat) :
    (result (allocTable s []).2 s.nextTable r).nextTable = s.nextTable + 1 ∧
    (result (allocTable s []).2 s.nextTable r).tensors = s.tensors ∧
    (result (allocTable s []).2 s.nextTable r).nextTensor = s.nextTensor := ⟨rfl, rfl, rfl⟩

/-- Previously allocated table fields survive fresh config allocation unless
the field is the explicit counter write. No tensor is allocated. -/
theorem allocated_old_field (s : Store n) (r q : Nat) (key : Key)
    (hq : q < s.nextTable) (h : q ≠ r ∨ key ≠ .name "evalCounter") :
    (result (allocTable s []).2 s.nextTable r).tables q key = s.tables q key := by
  rw [result_field_preserved _ _ _ _ _ h]
  simp [allocTable, Nat.ne_of_lt hq]

theorem default_dampening (s : Store n) (c r : Nat) (mu : ℝ)
    (hm : s.tables c (.name "momentum") = .number mu)
    (hd : s.tables c (.name "dampening") = .nil) :
    lookupLocal (result s c r).locals "damp" = .number mu := by
  simpa [hm, hd] using (result_locals s c r).2.2.2.2.2.2.1

theorem false_dampening (s : Store n) (c r : Nat) (mu : ℝ)
    (hm : s.tables c (.name "momentum") = .number mu)
    (hd : s.tables c (.name "dampening") = .boolean false) :
    lookupLocal (result s c r).locals "damp" = .number mu := by
  simpa [hm, hd] using (result_locals s c r).2.2.2.2.2.2.1

theorem nil_false_rate (s : Store n) (c r : Nat)
    (h : s.tables c (.name "learningRate") = .nil ∨
      s.tables c (.name "learningRate") = .boolean false) :
    lookupLocal (result s c r).locals "lr" = .number ((1 / 1000 : ℚ) : ℝ) := by
  rcases h with h | h <;> simpa [h] using (result_locals s c r).2.2.1

theorem explicit_zero_rate (s : Store n) (c r : Nat)
    (h : s.tables c (.name "learningRate") = .number 0) :
    lookupLocal (result s c r).locals "lr" = .number 0 := by
  simpa [h] using (result_locals s c r).2.2.1

theorem nil_false_counter (s : Store n) (c r : Nat)
    (h : s.tables r (.name "evalCounter") = .nil ∨
      s.tables r (.name "evalCounter") = .boolean false) :
    (result s c r).tables r (.name "evalCounter") = .number 0 ∧
    lookupLocal (result s c r).locals "nevals" = .number 0 := by
  constructor
  · rcases h with h | h <;> simpa [counterValue, h] using result_counter s c r
  · rcases h with h | h <;>
      simpa [counterValue, h] using (result_locals s c r).2.2.2.2.2.2.2.2.2.2

theorem explicit_zero_dampening (s : Store n) (c r : Nat)
    (hd : s.tables c (.name "dampening") = .number 0) :
    lookupLocal (result s c r).locals "damp" = .number 0 := by
  simpa [hd] using (result_locals s c r).2.2.2.2.2.2.1

theorem counter_not_incremented (s : Store n) (c r : Nat) (t : ℝ)
    (ht : s.tables r (.name "evalCounter") = .number t) :
    (result s c r).tables r (.name "evalCounter") = .number t ∧
    lookupLocal (result s c r).locals "nevals" = .number t := by
  constructor
  · simpa [counterValue, ht] using result_counter s c r
  · simpa [counterValue, ht] using (result_locals s c r).2.2.2.2.2.2.2.2.2.2

/-- Numeric Nesterov data are retained, not converted to Boolean false. -/
theorem truthy_nesterov_zero (s : Store n) (c r : Nat)
    (h : s.tables c (.name "nesterov") = .number 0) :
    lookupLocal (result s c r).locals "nesterov" = .number 0 := by
  simpa [h] using (result_locals s c r).2.2.2.2.2.2.2.1

theorem truthy_wrong_sort_rate (s : Store n) (c r : Nat)
    (h : s.tables c (.name "learningRate") = .boolean true) :
    lookupLocal (result s c r).locals "lr" = .boolean true := by
  simpa [h] using (result_locals s c r).2.2.1

theorem raw_vector_reference (s : Store n) (c r q : Nat)
    (h : s.tables c (.name "learningRates") = .tensorRef q) :
    lookupLocal (result s c r).locals "lrs" = .tensorRef q ∧
    readTensor (result s c r) q = readTensor s q := by
  exact ⟨by simpa [h] using (result_locals s c r).2.2.2.2.2.2.2.2.1, rfl⟩

/-- Numeric zero configuration is truthy; its first field lookup fails. -/
theorem zero_config_rejected (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (hc : lookupLocal s.locals "config" = .number 0) :
    exec cb (fuel + 18) statements s = none := by
  cases hs : (lookupLocal s.locals "state").truthy <;>
    simp [statements, aliasStatements, numericBindings, DefaultBinding.statement,
      exec, execStmt, evalList, eval, firstValue, getField, hc, hs,
      bindLocals]

/-- Nil and false local configurations both follow the same allocating branch. -/
theorem nil_false_allocate (cb : Vec n → ℝ × Vec n) (fuel : Nat) (s : Store n)
    (hc : lookupLocal s.locals "config" = .nil ∨
      lookupLocal s.locals "config" = .boolean false)
    (hs : lookupLocal s.locals "state" = .nil ∨
      lookupLocal s.locals "state" = .boolean false) :
    exec cb (fuel + 18) statements s =
      some (.next, result (allocTable s []).2 s.nextTable s.nextTable) := by
  apply exec_entry_allocated_shared
  · rcases hc with h | h <;> simp [h, Value.truthy]
  · rcases hs with h | h <;> simp [h, Value.truthy]

/-- The execution result and inherited dampening are connected without an
assumed post-state or execution equation. -/
theorem executed_shared_default_dampening (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (c : Nat) (mu : ℝ)
    (hlc : lookupLocal s.locals "config" = .tableRef c)
    (hls : (lookupLocal s.locals "state").truthy = false) (hc : c < s.nextTable)
    (hm : s.tables c (.name "momentum") = .number mu)
    (hd : s.tables c (.name "dampening") = .nil) :
    exec cb (fuel + 18) statements s = some (.next, result s c c) ∧
    lookupLocal (result s c c).locals "damp" = .number mu ∧
    (result s c c).tensors = s.tensors := by
  exact ⟨exec_entry_shared cb fuel s c hlc hls hc,
    default_dampening s c c mu hm hd, rfl⟩

end AdamW.Lua.SGDEntry
