import AdamW.Lua.CallbackSemantics

/-! UNAPPLIED, UNCOMPILED proof-source candidates for the proposed shared
expression extension. These are not a compiled compatibility result or an
acceptance theorem for any complete source file. -/

noncomputable section
namespace AdamW.Lua.SGDExpressions

variable {n : Nat}

def assertionMessage : String :=
  "\"Nesterov momentum requires a momentum and zero dampening\""

def assertionContents : String :=
  "Nesterov momentum requires a momentum and zero dampening"

theorem assertionMessage_decode :
    decodeAsciiString assertionMessage = some assertionContents := by
  decide +kernel

theorem empty_string_decode : decodeAsciiString "\"\"" = some "" := by
  decide +kernel

theorem escape_rejected : decodeAsciiString "\"a\\n\"" = none := by
  decide +kernel

theorem suffix_rejected : decodeAsciiString "\"a\"extra" = none := by
  decide +kernel

theorem single_quote_accepted : decodeAsciiString "'a'" = some "a" := by
  decide +kernel

theorem unterminated_rejected : decodeAsciiString "\"a" = none := by
  decide +kernel

theorem newline_rejected : decodeAsciiString "\"a\nb\"" = none := by
  decide +kernel

theorem string_truthy (contents : String) : (Value.string contents).truthy = true := rfl

theorem empty_string_truthy : (Value.string "").truthy = true := rfl

theorem string_number_distinct (contents : String) (x : ℝ) :
    valueEq (.string contents) (.number x) = false := rfl

theorem numeric_zero_truthy : (Value.number 0).truthy = true := rfl

theorem numeral_zero : decimal "0" = some 0 := by
  decide +kernel

/-- The effectful subexpression's resulting store is retained. -/
theorem eval_not (cb : Vec n → ℝ × Vec n) (fuel : Nat) (e : Expr) (s : Store n) :
    eval cb (fuel + 1) (.logicalNot e) s =
      (eval cb fuel e s).map (fun r => ([.boolean (!(firstValue r.1).truthy)], r.2)) := by
  simp only [eval]
  cases eval cb fuel e s <;> rfl

theorem evalWithCallback_not (cb : StoreCallback n) (fuel : Nat)
    (e : Expr) (s : Store n) :
    evalWithCallback cb (fuel + 1) (.logicalNot e) s =
      (evalWithCallback cb fuel e s).map
        (fun r => ([.boolean (!(firstValue r.1).truthy)], r.2)) := by
  simp only [evalWithCallback]
  cases evalWithCallback cb fuel e s <;> rfl

/-- Only the left operand is evaluated on the falsey branch. On the other
branch the right operand uses the left operand's resulting store. -/
theorem eval_and (cb : Vec n → ℝ × Vec n) (fuel : Nat) (a b : Expr) (s : Store n) :
    eval cb (fuel + 1) (.binary .andThen a b) s =
      (eval cb fuel a s).bind (fun r =>
        if (firstValue r.1).truthy then
          (eval cb fuel b r.2).map (fun t => ([firstValue t.1], t.2))
        else some ([firstValue r.1], r.2)) := by
  simp only [eval]
  cases eval cb fuel a s with
  | none => rfl
  | some r =>
      simp only [bind, pure, Option.bind_some]
      cases ht : (firstValue r.1).truthy
      · rfl
      · cases eval cb fuel b r.2 <;> rfl

theorem evalWithCallback_and (cb : StoreCallback n) (fuel : Nat)
    (a b : Expr) (s : Store n) :
    evalWithCallback cb (fuel + 1) (.binary .andThen a b) s =
      (evalWithCallback cb fuel a s).bind (fun r =>
        if (firstValue r.1).truthy then
          (evalWithCallback cb fuel b r.2).map (fun t => ([firstValue t.1], t.2))
        else some ([firstValue r.1], r.2)) := by
  simp only [evalWithCallback]
  cases evalWithCallback cb fuel a s with
  | none => rfl
  | some r =>
      simp only [bind, pure, Option.bind_some]
      cases ht : (firstValue r.1).truthy
      · rfl
      · cases evalWithCallback cb fuel b r.2 <;> rfl

/-- These are generic compositional laws, not hypotheses asserting the
execution of a source program or the SGD prefix. -/
theorem eval_and_false (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (a b : Expr) (s t : Store n) (vs : List Value)
    (ha : eval cb fuel a s = some (vs, t)) (hv : (firstValue vs).truthy = false) :
    eval cb (fuel + 1) (.binary .andThen a b) s = some ([firstValue vs], t) := by
  simp [eval_and, ha, hv]

theorem evalWithCallback_and_false (cb : StoreCallback n) (fuel : Nat)
    (a b : Expr) (s t : Store n) (vs : List Value)
    (ha : evalWithCallback cb fuel a s = some (vs, t))
    (hv : (firstValue vs).truthy = false) :
    evalWithCallback cb (fuel + 1) (.binary .andThen a b) s =
      some ([firstValue vs], t) := by
  simp [evalWithCallback_and, ha, hv]

theorem not_zero (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (h : lookupLocal s.locals "v" = .number 0) :
    eval cb (fuel + 2) (.logicalNot (.name "v")) s =
      some ([.boolean false], s) := by
  simp [eval, h, firstValue, Value.truthy]

theorem skip_allocation (cb : Vec n → ℝ × Vec n) (fuel : Nat) (s : Store n) :
    eval cb (fuel + 3) (.binary .andThen .nil (.table [])) s =
      some ([.nil], s) := rfl

theorem skip_allocation_with_callback (cb : StoreCallback n) (fuel : Nat)
    (s : Store n) :
    evalWithCallback cb (fuel + 3) (.binary .andThen .nil (.table [])) s =
      some ([.nil], s) := rfl

theorem zero_evaluates_right (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (h : lookupLocal s.locals "v" = .number 0) :
    eval cb (fuel + 3) (.binary .andThen (.name "v") (.table [])) s =
      some ([.tableRef s.nextTable], (allocTable s []).2) := by
  simp [eval, evalList, h, firstValue, Value.truthy, allocTable]

theorem zero_evaluates_right_with_callback (cb : StoreCallback n) (fuel : Nat)
    (s : Store n) (h : lookupLocal s.locals "v" = .number 0) :
    evalWithCallback cb (fuel + 3) (.binary .andThen (.name "v") (.table [])) s =
      some ([.tableRef s.nextTable], (allocTable s []).2) := by
  simp [evalWithCallback, evalListWithCallback, h, firstValue, Value.truthy, allocTable]

theorem assert_returns_arguments (cb : Vec n → ℝ × Vec n) (s : Store n)
    (args : List Value) (h : (firstValue args).truthy = true) :
    callBuiltin cb s (.builtin .assertion) args = some (args, s) := by
  simp [callBuiltin, h]

theorem assert_false_fails (cb : Vec n → ℝ × Vec n) (s : Store n)
    (args : List Value) (h : (firstValue args).truthy = false) :
    callBuiltin cb s (.builtin .assertion) args = none := by
  simp [callBuiltin, h]

theorem assert_no_argument_fails (cb : Vec n → ℝ × Vec n) (s : Store n) :
    callBuiltin cb s (.builtin .assertion) [] = none := rfl

theorem stored_assert_dispatch (cb : StoreCallback n) (fuel : Nat)
    (s : Store n) (args : List Value) :
    callBuiltinWithCallback cb fuel s (.builtin .assertion) args =
      if (firstValue args).truthy then some (args, s) else none := rfl

/-- Literal arguments have no storage effects; the callee is obtained by
ordinary local/environment lookup, not recognized by the name at runtime. -/
theorem resolved_assert (cb : Vec n → ℝ × Vec n) (fuel : Nat) (s : Store n)
    (literal contents : String)
    (hs : decodeAsciiString literal = some contents)
    (ha : lookupLocal s.locals "assert" = .builtin .assertion) :
    eval cb (fuel + 5)
      (.call (.name "assert") [.name "condition", .string literal]) s =
      if (lookupLocal s.locals "condition").truthy then
        some ([lookupLocal s.locals "condition", .string contents], s)
      else none := by
  cases ht : (lookupLocal s.locals "condition").truthy <;>
    simp [eval, evalList, callBuiltin, firstValue, ha, hs, ht]

theorem stored_resolved_assert (cb : StoreCallback n) (fuel : Nat) (s : Store n)
    (literal contents : String)
    (hs : decodeAsciiString literal = some contents)
    (ha : lookupLocal s.locals "assert" = .builtin .assertion) :
    evalWithCallback cb (fuel + 5)
      (.call (.name "assert") [.name "condition", .string literal]) s =
      if (lookupLocal s.locals "condition").truthy then
        some ([lookupLocal s.locals "condition", .string contents], s)
      else none := by
  cases ht : (lookupLocal s.locals "condition").truthy <;>
    simp [evalWithCallback, evalListWithCallback, callBuiltinWithCallback,
      callBuiltin, firstValue, ha, hs, ht]

theorem shadowed_assert_fails (cb : Vec n → ℝ × Vec n) (fuel : Nat) (s : Store n)
    (ha : lookupLocal s.locals "assert" = .nil) :
    eval cb (fuel + 3) (.call (.name "assert") [.boolean true]) s = none := by
  simp [eval, evalList, callBuiltin, firstValue, ha]

theorem replaced_assert_calls_sqrt (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (ha : lookupLocal s.locals "assert" = .builtin .squareRoot) :
    eval cb (fuel + 3) (.call (.name "assert") [.number "0"]) s =
      some ([.number (Real.sqrt 0)], s) := by
  simp [eval, evalList, callBuiltin, firstValue, ha, numeral_zero]

def assertionCondition : Expr :=
  .binary .orElse (.logicalNot (.name "nesterov"))
    (.paren (.binary .andThen
      (.binary .gt (.name "mom") (.number "0"))
      (.binary .eq (.name "damp") (.number "0"))))

def assertionStatement : Stmt :=
  .invoke (.call (.name "assert") [assertionCondition, .string assertionMessage])

private theorem boolean_truthy (b : Bool) : (Value.boolean b).truthy = b := by
  cases b <;> rfl

/-- A transcription of the assertion only, not a source acceptance theorem.
False means Option.none, which carries no surviving store or error payload. -/
theorem assertion_statement (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (s : Store n) (nesterov : Value) (mom damp : ℝ)
    (ha : lookupLocal s.locals "assert" = .builtin .assertion)
    (hn : lookupLocal s.locals "nesterov" = nesterov)
    (hm : lookupLocal s.locals "mom" = .number mom)
    (hd : lookupLocal s.locals "damp" = .number damp) :
    execStmt cb (fuel + 16) assertionStatement s =
      if !nesterov.truthy || decide (0 < mom ∧ damp = 0) then some (.next, s) else none := by
  cases ht : nesterov.truthy <;>
    by_cases hp : 0 < mom <;> by_cases hz : damp = 0 <;>
    simp [assertionStatement, assertionCondition, execStmt, eval, evalList,
      callBuiltin, binary, valueEq, firstValue, boolean_truthy, ha, hn, hm, hd,
      ht, hp, hz, numeral_zero, assertionMessage_decode]

theorem assertion_statement_with_callback (cb : StoreCallback n) (fuel : Nat)
    (s : Store n) (nesterov : Value) (mom damp : ℝ)
    (ha : lookupLocal s.locals "assert" = .builtin .assertion)
    (hn : lookupLocal s.locals "nesterov" = nesterov)
    (hm : lookupLocal s.locals "mom" = .number mom)
    (hd : lookupLocal s.locals "damp" = .number damp) :
    execStmtWithCallback cb (fuel + 16) assertionStatement s =
      if !nesterov.truthy || decide (0 < mom ∧ damp = 0) then some (.next, s) else none := by
  cases ht : nesterov.truthy <;>
    by_cases hp : 0 < mom <;> by_cases hz : damp = 0 <;>
    simp [assertionStatement, assertionCondition, execStmtWithCallback,
      evalWithCallback, evalListWithCallback, callBuiltinWithCallback,
      callBuiltin, binary, valueEq, firstValue, boolean_truthy, ha, hn, hm, hd,
      ht, hp, hz, numeral_zero, assertionMessage_decode]

end AdamW.Lua.SGDExpressions
