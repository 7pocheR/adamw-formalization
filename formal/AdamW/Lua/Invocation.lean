import AdamW.Lua.Semantics

/-! Entry to an already resolved, non-vararg function. Global installation and
path lookup are not performed here. The parsed parameter list is used verbatim.
The existing real body interpreter remains unchanged. -/

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

structure InvocationEnvironment where
  captured : List (List (String × Value)) := []
  globals : List (String × Value) := []

def enterFunction (environment : InvocationEnvironment) (f : Function)
    (arguments : List Value) (caller : Store n) : Store n :=
  bindLocals { caller with locals := [] :: (environment.captured ++ [environment.globals]) }
    f.params arguments

def finishInvocation (caller : Store n) (result : Flow × Store n) : List Value × Store n :=
  (match result.1 with | .next => [] | .returned vs => vs,
    { result.2 with locals := caller.locals })

def invokeResolved (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (arguments : List Value)
    (caller : Store n) : Option (List Value × Store n) :=
  (exec callback fuel f.body (enterFunction environment f arguments caller)).map
    (finishInvocation caller)

def invokeParsedSource (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (source : String) (arguments : List Value)
    (caller : Store n) : Option (List Value × Store n) :=
  (parseSource source).bind (fun f => invokeResolved callback fuel environment f arguments caller)

theorem invokeParsedSource_of_accepted (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (source : String) (f : Function)
    (arguments : List Value) (caller : Store n) (h : checkSource source f = true) :
    invokeParsedSource callback fuel environment source arguments caller =
      invokeResolved callback fuel environment f arguments caller := by
  simp [invokeParsedSource, checkSource_parses h]

theorem enterFunction_no_dynamic_scope (environment : InvocationEnvironment)
    (f : Function) (arguments : List Value) (caller : Store n)
    (frames : List (List (String × Value))) :
    enterFunction environment f arguments { caller with locals := frames } =
      enterFunction environment f arguments caller := rfl

theorem bindLocals_ignore_extra (s : Store n) (names : List String)
    (arguments extra : List Value) (h : names.length ≤ arguments.length) :
    bindLocals s names (arguments ++ extra) = bindLocals s names arguments := by
  induction names generalizing s arguments with
  | nil => rfl
  | cons name names ih =>
      cases arguments with
      | nil => simp at h
      | cons v vs =>
          simpa [bindLocals, firstValue] using
            ih (bindLocal s name v) vs (by simpa using h)

theorem enterFunction_ignore_extra (environment : InvocationEnvironment)
    (f : Function) (arguments extra : List Value) (caller : Store n)
    (h : f.params.length ≤ arguments.length) :
    enterFunction environment f (arguments ++ extra) caller =
      enterFunction environment f arguments caller :=
  bindLocals_ignore_extra _ _ _ _ h

theorem invokeResolved_ignore_extra (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (arguments extra : List Value)
    (caller : Store n) (h : f.params.length ≤ arguments.length) :
    invokeResolved callback fuel environment f (arguments ++ extra) caller =
      invokeResolved callback fuel environment f arguments caller := by
  simp only [invokeResolved, enterFunction_ignore_extra environment f arguments extra caller h]

theorem invokeResolved_of_body (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (arguments : List Value)
    (caller out : Store n) (flow : Flow)
    (h : exec callback fuel f.body (enterFunction environment f arguments caller) =
      some (flow, out)) :
    invokeResolved callback fuel environment f arguments caller =
      some (finishInvocation caller (flow, out)) := by simp [invokeResolved, h]

theorem invokeResolved_restores_locals (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (arguments : List Value)
    (caller out : Store n) (values : List Value)
    (h : invokeResolved callback fuel environment f arguments caller = some (values, out)) :
    out.locals = caller.locals := by
  unfold invokeResolved at h
  cases he : exec callback fuel f.body (enterFunction environment f arguments caller) with
  | none => simp [he] at h
  | some result =>
      simp only [he, Option.map_some, Option.some.injEq] at h
      have hs := congrArg (fun r : List Value × Store n => r.2.locals) h
      exact hs.symm

theorem enterFunction_single_missing (environment : InvocationEnvironment)
    (name : String) (caller : Store n) (body : List Stmt) (path : List String) :
    lookupLocal (enterFunction environment ⟨path, [name], body⟩ [] caller).locals name =
      .nil := by
  simp [enterFunction, bindLocals, firstValue, bindLocal, lookupLocal, lookupFrame]

/-- A nil parameter shadows captured/global names rather than falling through. -/
theorem nil_parameter_shadows_global (caller : Store n) (v : Value) :
    lookupLocal (enterFunction ⟨[], [("x", v)]⟩ ⟨["f"], ["x"], []⟩ [] caller).locals
      "x" = .nil := enterFunction_single_missing _ _ _ _ _

end AdamW.Lua
