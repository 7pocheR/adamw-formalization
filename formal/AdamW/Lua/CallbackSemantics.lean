import AdamW.Lua.Invocation

/-! Store-aware dispatch for an already resolved callback marker. Noncallback
operations reuse the concrete callBuiltin implementation. The pure and
store-aware paths cover the same expression constructors and evaluation order. -/

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

abbrev StoreCallback (n : Nat) :=
  Nat → Store n → List Value → Option (List Value × Store n)

def freshCallback (callback : Vec n → ℝ × Vec n) : StoreCallback n :=
  fun _ s args => callBuiltin callback s (.builtin .callback) args

def callBuiltinWithCallback (callback : StoreCallback n) (fuel : Nat)
    (s : Store n) (callee : Value) (args : List Value) :
    Option (List Value × Store n) :=
  match callee with
  | .builtin .callback => callback fuel s args
  | _ => callBuiltin (fun _ => (0, 0)) s callee args

theorem callBuiltinWithCallback_noncallback (callback : StoreCallback n)
    (original : Vec n → ℝ × Vec n) (fuel : Nat) (s : Store n)
    (callee : Value) (args : List Value) (h : callee ≠ .builtin .callback) :
    callBuiltinWithCallback callback fuel s callee args =
      callBuiltin original s callee args := by
  cases callee <;> simp only [callBuiltinWithCallback]
  all_goals first
    | rfl
    | rename_i b
      cases b
      · exact (h rfl).elim
      all_goals cases args with
        | nil => rfl
        | cons a rest => cases a <;> cases rest <;> rfl

theorem callBuiltinWithCallback_fresh (callback : Vec n → ℝ × Vec n)
    (fuel : Nat) (s : Store n) (callee : Value) (args : List Value) :
    callBuiltinWithCallback (freshCallback callback) fuel s callee args =
      callBuiltin callback s callee args := by
  by_cases h : callee = .builtin .callback
  · subst callee; rfl
  · exact callBuiltinWithCallback_noncallback _ _ _ _ _ _ h

mutual
def evalWithCallback (callback : StoreCallback n) : Nat → Expr → Store n →
    Option (List Value × Store n)
  | 0, _, _ => none
  | fuel + 1, e, s => do
    match e with
    | .name name => pure ([lookupLocal s.locals name], s)
    | .number literal =>
        let q ← decimal literal
        pure ([.number (q : ℝ)], s)
    | .string literal =>
        let contents ← decodeAsciiString literal
        pure ([.string contents], s)
    | .nil => pure ([.nil], s)
    | .boolean b => pure ([.boolean b], s)
    | .table entries =>
        let (values, s) ← evalListWithCallback callback fuel entries s
        let (v, s) := allocTable s values
        pure ([v], s)
    | .field e key =>
        let (values, s) ← evalWithCallback callback fuel e s
        let v ← getField s (firstValue values) key
        pure ([v], s)
    | .paren e =>
        let (values, s) ← evalWithCallback callback fuel e s
        pure ([firstValue values], s)
    | .neg e =>
        let (values, s) ← evalWithCallback callback fuel e s
        let .number x := firstValue values | none
        pure ([.number (-x)], s)
    | .logicalNot e =>
        let (values, s) ← evalWithCallback callback fuel e s
        pure ([.boolean (!(firstValue values).truthy)], s)
    | .binary .orElse a b =>
        let (values, s) ← evalWithCallback callback fuel a s
        if (firstValue values).truthy then pure ([firstValue values], s) else do
          let (values, s) ← evalWithCallback callback fuel b s
          pure ([firstValue values], s)
    | .binary .andThen a b =>
        let (values, s) ← evalWithCallback callback fuel a s
        if (firstValue values).truthy then do
          let (values, s) ← evalWithCallback callback fuel b s
          pure ([firstValue values], s)
        else pure ([firstValue values], s)
    | .binary op a b =>
        let (va, s) ← evalWithCallback callback fuel a s
        let (vb, s) ← evalWithCallback callback fuel b s
        let v ← binary op (firstValue va) (firstValue vb)
        pure ([v], s)
    | .call f args =>
        let (callee, s) ← evalWithCallback callback fuel f s
        let (args, s) ← evalListWithCallback callback fuel args s
        callBuiltinWithCallback callback fuel s (firstValue callee) args
    | .method e m args =>
        let (receiver, s) ← evalWithCallback callback fuel e s
        let (args, s) ← evalListWithCallback callback fuel args s
        let (v, s) ← callMethod s (firstValue receiver) m args
        pure ([v], s)

def evalListWithCallback (callback : StoreCallback n) : Nat → List Expr → Store n →
    Option (List Value × Store n)
  | 0, _, _ => none
  | _ + 1, [], s => some ([], s)
  | fuel + 1, e :: rest, s => do
      let (values, s) ← evalWithCallback callback fuel e s
      if rest.isEmpty then pure (values, s) else do
        let (tail, s) ← evalListWithCallback callback fuel rest s
        pure (firstValue values :: tail, s)
end

mutual
def execWithCallback (callback : StoreCallback n) : Nat → List Stmt → Store n →
    Option (Flow × Store n)
  | 0, _, _ => none
  | _ + 1, [], s => some (.next, s)
  | fuel + 1, statement :: rest, s => do
      let (flow, s) ← execStmtWithCallback callback fuel statement s
      match flow with
      | .next => execWithCallback callback fuel rest s
      | .returned values => pure (.returned values, s)

def execStmtWithCallback (callback : StoreCallback n) : Nat → Stmt → Store n →
    Option (Flow × Store n)
  | 0, _, _ => none
  | fuel + 1, statement, s => do
      match statement with
      | .localBind names values =>
          let (values, s) ← evalListWithCallback callback fuel values s
          pure (.next, bindLocals s names values)
      | .assignLocal name value =>
          let (values, s) ← evalWithCallback callback fuel value s
          let s ← assignLocal s name (firstValue values)
          pure (.next, s)
      | .assignField base key value =>
          let (bases, s) ← evalWithCallback callback fuel base s
          let (values, s) ← evalWithCallback callback fuel value s
          let s ← setField s (firstValue bases) key (firstValue values)
          pure (.next, s)
      | .invoke e =>
          let (_, s) ← evalWithCallback callback fuel e s
          pure (.next, s)
      | .branch c body =>
          let (condition, s) ← evalWithCallback callback fuel c s
          if (firstValue condition).truthy then do
            let (flow, s) ← execWithCallback callback fuel body (pushScope s)
            pure (flow, popScope s)
          else pure (.next, s)
      | .branchElse c body alternative =>
          let (condition, s) ← evalWithCallback callback fuel c s
          let (flow, s) ← execWithCallback callback fuel
            (if (firstValue condition).truthy then body else alternative) (pushScope s)
          pure (flow, popScope s)
      | .branchElseIf c body alternative =>
          let (condition, s) ← evalWithCallback callback fuel c s
          if (firstValue condition).truthy then do
            let (flow, s) ← execWithCallback callback fuel body (pushScope s)
            pure (flow, popScope s)
          else execStmtWithCallback callback fuel alternative s
      | .ret values =>
          let (values, s) ← evalListWithCallback callback fuel values s
          pure (.returned values, s)
end


def invokeResolvedWithCallback (callback : StoreCallback n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (arguments : List Value)
    (caller : Store n) : Option (List Value × Store n) :=
  (execWithCallback callback fuel f.body (enterFunction environment f arguments caller)).map
    (finishInvocation caller)

private theorem eval_fresh_pair (callback : Vec n → ℝ × Vec n) (fuel : Nat) :
    (∀ e s, evalWithCallback (freshCallback callback) fuel e s = eval callback fuel e s) ∧
    (∀ es s, evalListWithCallback (freshCallback callback) fuel es s =
      evalList callback fuel es s) := by
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
      constructor
      · intro e s
        cases e <;>
          simp only [evalWithCallback, eval, ih.1, ih.2, callBuiltinWithCallback_fresh] <;>
          try rfl
      · intro es s
        cases es <;> simp only [evalListWithCallback, evalList, ih.1, ih.2]

theorem evalWithCallback_fresh (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (e : Expr) (s : Store n) :
    evalWithCallback (freshCallback callback) fuel e s = eval callback fuel e s :=
  (eval_fresh_pair callback fuel).1 e s

theorem evalListWithCallback_fresh (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (es : List Expr) (s : Store n) :
    evalListWithCallback (freshCallback callback) fuel es s = evalList callback fuel es s :=
  (eval_fresh_pair callback fuel).2 es s

private theorem exec_fresh_pair (callback : Vec n → ℝ × Vec n) (fuel : Nat) :
    (∀ ss s, execWithCallback (freshCallback callback) fuel ss s = exec callback fuel ss s) ∧
    (∀ st s, execStmtWithCallback (freshCallback callback) fuel st s =
      execStmt callback fuel st s) := by
  induction fuel with
  | zero => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  | succ fuel ih =>
      constructor
      · intro ss s
        cases ss <;> simp only [execWithCallback, exec, ih.1, ih.2]
        rfl
      · intro st s
        cases st <;> simp only [execStmtWithCallback, execStmt, ih.1, ih.2,
          evalWithCallback_fresh, evalListWithCallback_fresh]

theorem execWithCallback_fresh (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (ss : List Stmt) (s : Store n) :
    execWithCallback (freshCallback callback) fuel ss s = exec callback fuel ss s :=
  (exec_fresh_pair callback fuel).1 ss s

theorem execStmtWithCallback_fresh (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (st : Stmt) (s : Store n) :
    execStmtWithCallback (freshCallback callback) fuel st s = execStmt callback fuel st s :=
  (exec_fresh_pair callback fuel).2 st s

theorem invokeResolvedWithCallback_fresh (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (f : Function) (args : List Value)
    (s : Store n) :
    invokeResolvedWithCallback (freshCallback callback) fuel environment f args s =
      invokeResolved callback fuel environment f args s := by
  simp only [invokeResolvedWithCallback, invokeResolved, execWithCallback_fresh]

namespace CallbackSafety

variable {α : Type*} {β : Type*}

/-- The three local bindings used to resolve calls in the Adam suffix. -/
def protectedFrames (frames : List (List (String × Value))) :=
  frames.map (fun fr => (lookupFrame fr "x", lookupFrame fr "math", lookupFrame fr "torch"))

def PrimitiveLocals (s : Store n) : Prop :=
  (∃ ref, lookupLocal s.locals "x" = .tensorRef ref) ∧
  lookupLocal s.locals "math" = .mathLib ∧ lookupLocal s.locals "torch" = .torchLib

private theorem lookupLocal_fold (frames : List (List (String × Value))) (key : String) :
    lookupLocal frames key =
      (frames.map (fun fr => lookupFrame fr key)).foldr (fun a b => a.getD b) .nil := by
  induction frames <;> simp_all [lookupLocal]

theorem primitiveLocals_of_frames (s t : Store n)
    (h : protectedFrames t.locals = protectedFrames s.locals) (hs : PrimitiveLocals s) :
    PrimitiveLocals t := by
  have hx := congrArg (List.map (fun a => a.1)) h
  have hm := congrArg (List.map (fun a => a.2.1)) h
  have ht := congrArg (List.map (fun a => a.2.2)) h
  simp only [protectedFrames, List.map_map, Function.comp_def] at hx hm ht
  simpa only [PrimitiveLocals, lookupLocal_fold, hx, hm, ht] using hs

theorem primitiveLocals_nonempty (s : Store n) (h : PrimitiveLocals s) : s.locals ≠ [] := by
  intro he
  obtain ⟨ref, hr⟩ := h.1
  simp [he, lookupLocal] at hr

theorem protectedFrames_bind (s : Store n) (name : String) (value : Value)
    (hne : s.locals ≠ []) (hx : name ≠ "x") (hm : name ≠ "math") (ht : name ≠ "torch") :
    protectedFrames (bindLocal s name value).locals = protectedFrames s.locals := by
  cases he : s.locals <;> simp_all [bindLocal, protectedFrames, lookupFrame]

theorem protectedFrames_pop {a b : List (List (String × Value))}
    (h : protectedFrames a = protectedFrames b) :
    protectedFrames a.tail = protectedFrames b.tail := by
  simpa [protectedFrames, List.map_tail] using congrArg List.tail h

/-- Equality of both computations plus preservation of the protected local
frames. This is a proof device, not a premise stored in the interpreter. -/
def Result (s : Store n) (a b : Option (α × Store n)) : Prop :=
  a = b ∧ ∀ r, a = some r → protectedFrames r.2.locals = protectedFrames s.locals

theorem Result.refl_of_locals (s : Store n) (a : Option (α × Store n))
    (h : ∀ r, a = some r → r.2.locals = s.locals) : Result s a a :=
  ⟨rfl, fun r hr => congrArg protectedFrames (h r hr)⟩

theorem Result.none (s : Store n) : Result s (none : Option (α × Store n)) none :=
  ⟨rfl, by simp⟩

theorem Result.pure (s : Store n) (v : α) : Result s (some (v, s)) (some (v, s)) :=
  ⟨rfl, by intro r h; cases h; rfl⟩

theorem Result.bind {s : Store n} {a b : Option (α × Store n)}
    {f g : α × Store n → Option (β × Store n)} (h : Result s a b)
    (hk : ∀ r, a = some r → Result r.2 (f r) (g r)) :
    Result s (a.bind f) (b.bind g) := by
  rcases h with ⟨he, hp⟩
  subst b
  cases ha : a with
  | none => exact Result.none s
  | some r =>
      have hr := hk r ha
      refine ⟨hr.1, ?_⟩
      intro out hout
      exact (hr.2 out hout).trans (hp r ha)

theorem Result.same_bind {s : Store n} (a : Option α)
    {f g : α → Option (β × Store n)} (h : ∀ v, Result s (f v) (g v)) :
    Result s (a.bind f) (a.bind g) := by
  cases a with
  | none => exact Result.none s
  | some v => exact h v

theorem callMethod_locals (s : Store n) (v : Value) (m : Method) (args : List Value)
    (r : Value × Store n) (h : callMethod s v m args = some r) : r.2.locals = s.locals := by
  unfold callMethod at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h
  all_goals try simp only [bind, writeTensor, Option.bind_eq_some_iff] at h
  all_goals repeat first
    | obtain ⟨_, _, h⟩ := h
    | split at h
  all_goals simp_all only [reduceCtorEq]

theorem setField_locals (s : Store n) (base : Value) (key : String) (value : Value)
    (out : Store n) (h : setField s base key value = some out) : out.locals = s.locals := by
  cases base <;> simp only [setField] at h <;> try contradiction
  split at h <;> simp_all only [Option.some.injEq, reduceCtorEq]
  cases h; rfl

inductive PrimitiveCallee : Expr → Prop where
  | newTensor : PrimitiveCallee (.field (.name "x") "new")
  | squareRoot : PrimitiveCallee (.field (.name "math") "sqrt")
  | emptyTensor : PrimitiveCallee (.field (.name "torch") "Tensor")

/-- A sufficient structural condition, not a replacement parser. Ordinary
field reads may return any value; only function-call positions are restricted. -/
inductive SafeExpr : Expr → Prop where
  | name (name) : SafeExpr (.name name)
  | number (literal) : SafeExpr (.number literal)
  | string (literal) : SafeExpr (.string literal)
  | nil : SafeExpr .nil
  | boolean (b) : SafeExpr (.boolean b)
  | table {es} (h : ∀ e ∈ es, SafeExpr e) : SafeExpr (.table es)
  | field {e key} (h : SafeExpr e) : SafeExpr (.field e key)
  | paren {e} (h : SafeExpr e) : SafeExpr (.paren e)
  | neg {e} (h : SafeExpr e) : SafeExpr (.neg e)
  | logicalNot {e} (h : SafeExpr e) : SafeExpr (.logicalNot e)
  | binary {op a b} (ha : SafeExpr a) (hb : SafeExpr b) : SafeExpr (.binary op a b)
  | call {f args} (hf : PrimitiveCallee f) (ha : ∀ a ∈ args, SafeExpr a) :
      SafeExpr (.call f args)
  | method {e m args} (he : SafeExpr e) (ha : ∀ a ∈ args, SafeExpr a) :
      SafeExpr (.method e m args)

inductive SafeStmt : Stmt → Prop where
  | localBind {names values}
      (hn : ∀ name ∈ names, name ≠ "x" ∧ name ≠ "math" ∧ name ≠ "torch")
      (hv : ∀ e ∈ values, SafeExpr e) : SafeStmt (.localBind names values)
  | assignField {base key value} (hb : SafeExpr base) (hv : SafeExpr value) :
      SafeStmt (.assignField base key value)
  | invoke {e} (he : SafeExpr e) : SafeStmt (.invoke e)
  | branch {c body} (hc : SafeExpr c) (hb : ∀ st ∈ body, SafeStmt st) :
      SafeStmt (.branch c body)
  | ret {values} (hv : ∀ e ∈ values, SafeExpr e) : SafeStmt (.ret values)

theorem primitiveCallee_resolution (a b : StoreCallback n) (fuel : Nat) (e : Expr)
    (s : Store n) (he : PrimitiveCallee e) (hp : PrimitiveLocals s) :
    evalWithCallback a fuel e s = evalWithCallback b fuel e s ∧
    ∀ r, evalWithCallback a fuel e s = some r →
      r.2 = s ∧ firstValue r.1 ≠ .builtin .callback := by
  rcases hp with ⟨⟨ref, hx⟩, hm, ht⟩
  cases he <;> cases fuel with
  | zero => simp [evalWithCallback]
  | succ fuel =>
      cases fuel with
      | zero => simp [evalWithCallback]
      | succ fuel =>
          simp only [evalWithCallback, hx, hm, ht, firstValue, List.headD_cons,
            bind, pure, Option.bind_some, getField]
          all_goals split <;> simp_all

theorem callBuiltin_locals (original : Vec n → ℝ × Vec n)
    (s : Store n) (callee : Value) (args : List Value) (r : List Value × Store n)
    (h : callBuiltin original s callee args = some r) :
    r.2.locals = s.locals := by
  unfold callBuiltin at h
  split at h
  all_goals try dsimp only [allocTensor] at h
  all_goals try split at h
  all_goals try simp_all only [allocTensor, bind, pure, Option.bind_eq_some_iff, reduceCtorEq]
  all_goals repeat obtain ⟨_, _, h⟩ := h
  all_goals rfl

theorem dispatch_result (a b : StoreCallback n) (fuel : Nat) (s : Store n)
    (callee : Value) (args : List Value) (hc : callee ≠ .builtin .callback) :
    Result s (callBuiltinWithCallback a fuel s callee args)
      (callBuiltinWithCallback b fuel s callee args) := by
  rw [callBuiltinWithCallback_noncallback a (fun _ => (0, 0)) _ _ _ _ hc,
    callBuiltinWithCallback_noncallback b (fun _ => (0, 0)) _ _ _ _ hc]
  exact Result.refl_of_locals _ _ (callBuiltin_locals _ _ _ _)

theorem Result.primitiveLocals {s : Store n} {a b : Option (α × Store n)}
    (h : Result s a b) (hp : PrimitiveLocals s) {r} (hr : a = some r) :
    PrimitiveLocals r.2 := primitiveLocals_of_frames _ _ (h.2 r hr) hp

private theorem safe_eval_pair (a b : StoreCallback n) (fuel : Nat) :
    (∀ e s, SafeExpr e → PrimitiveLocals s →
      Result s (evalWithCallback a fuel e s) (evalWithCallback b fuel e s)) ∧
    (∀ es s, (∀ e ∈ es, SafeExpr e) → PrimitiveLocals s →
      Result s (evalListWithCallback a fuel es s) (evalListWithCallback b fuel es s)) := by
  induction fuel with
  | zero => exact ⟨fun _ s _ _ => Result.none s, fun _ s _ _ => Result.none s⟩
  | succ fuel ih =>
      constructor
      · intro e s he hp
        cases he with
        | name name => exact Result.pure _ _
        | nil => exact Result.pure _ _
        | boolean v => exact Result.pure _ _
        | number literal =>
            exact Result.same_bind (decimal literal) (fun _ => Result.pure _ _)
        | string literal =>
            exact Result.same_bind (decodeAsciiString literal) (fun _ => Result.pure _ _)
        | logicalNot he =>
            apply (ih.1 _ s he hp).bind
            intro r _
            exact Result.pure _ _
        | table hes =>
            apply (ih.2 _ s hes hp).bind
            intro r _
            exact Result.refl_of_locals _ _ (by intro out h; cases h; rfl)
        | field he =>
            apply (ih.1 _ s he hp).bind
            intro r _
            exact Result.same_bind (getField r.2 (firstValue r.1) _) (fun _ => Result.pure _ _)
        | paren he =>
            apply (ih.1 _ s he hp).bind
            intro r _
            exact Result.pure _ _
        | neg he =>
            apply (ih.1 _ s he hp).bind
            intro r _
            rcases r with ⟨vs, t⟩
            dsimp only
            cases firstValue vs <;> first | exact Result.none _ | exact Result.pure _ _
        | @binary op x y hx hy =>
            have h₁ := ih.1 x s hx hp
            have hb : Result s
                (do let (vx, t) ← evalWithCallback a fuel x s
                    let (vy, u) ← evalWithCallback a fuel y t
                    let v ← binary op (firstValue vx) (firstValue vy)
                    pure ([v], u))
                (do let (vx, t) ← evalWithCallback b fuel x s
                    let (vy, u) ← evalWithCallback b fuel y t
                    let v ← binary op (firstValue vx) (firstValue vy)
                    pure ([v], u)) := by
              apply h₁.bind
              intro r hr
              apply (ih.1 y r.2 hy (h₁.primitiveLocals hp hr)).bind
              intro t _
              exact Result.same_bind _ (fun _ => Result.pure _ _)
            cases op <;> try exact hb
            case orElse =>
              apply h₁.bind
              intro r hr
              rcases r with ⟨vs, t⟩
              dsimp only
              split
              · exact Result.pure _ _
              · apply (ih.1 y t hy (h₁.primitiveLocals hp hr)).bind
                intro t _
                exact Result.pure _ _
            case andThen =>
              apply h₁.bind
              intro r hr
              rcases r with ⟨vs, t⟩
              dsimp only
              split
              · apply (ih.1 y t hy (h₁.primitiveLocals hp hr)).bind
                intro t _
                exact Result.pure _ _
              · exact Result.pure _ _
        | @call f args hf ha =>
            have hc := primitiveCallee_resolution a b fuel f s hf hp
            have h₁ : Result s (evalWithCallback a fuel f s) (evalWithCallback b fuel f s) :=
              ⟨hc.1, fun r hr => by rw [(hc.2 r hr).1]⟩
            apply h₁.bind
            intro r hr
            apply (ih.2 args r.2 ha (h₁.primitiveLocals hp hr)).bind
            intro t _
            exact dispatch_result a b fuel t.2 (firstValue r.1) t.1 (hc.2 r hr).2
        | @method e m args he ha =>
            have h₁ := ih.1 e s he hp
            apply h₁.bind
            intro r hr
            apply (ih.2 args r.2 ha (h₁.primitiveLocals hp hr)).bind
            intro t _
            apply (Result.refl_of_locals t.2 (callMethod t.2 (firstValue r.1) m t.1)
              (callMethod_locals _ _ _ _)).bind
            intro u _
            exact Result.pure _ _
      · intro es s hes hp
        cases es with
        | nil => exact Result.pure _ _
        | cons e es =>
            have h₁ := ih.1 e s (hes e (by simp)) hp
            apply h₁.bind
            intro r hr
            rcases r with ⟨vs, t⟩
            dsimp only
            split
            · exact Result.pure _ _
            · apply (ih.2 es t (fun x hx => hes x (by simp [hx]))
                (h₁.primitiveLocals hp hr)).bind
              intro t _
              exact Result.pure _ _

theorem safe_eval (a b : StoreCallback n) (fuel : Nat) (e : Expr) (s : Store n)
    (he : SafeExpr e) (hp : PrimitiveLocals s) :
    Result s (evalWithCallback a fuel e s) (evalWithCallback b fuel e s) :=
  (safe_eval_pair a b fuel).1 e s he hp

theorem safe_evalList (a b : StoreCallback n) (fuel : Nat) (es : List Expr) (s : Store n)
    (he : ∀ e ∈ es, SafeExpr e) (hp : PrimitiveLocals s) :
    Result s (evalListWithCallback a fuel es s) (evalListWithCallback b fuel es s) :=
  (safe_eval_pair a b fuel).2 es s he hp

theorem protectedFrames_bindLocals (s : Store n) (names : List String) (values : List Value)
    (hp : PrimitiveLocals s)
    (hn : ∀ name ∈ names, name ≠ "x" ∧ name ≠ "math" ∧ name ≠ "torch") :
    protectedFrames (bindLocals s names values).locals = protectedFrames s.locals := by
  induction names generalizing s values with
  | nil => rfl
  | cons name names ih =>
      have hname := hn name (by simp)
      have hb := protectedFrames_bind s name (firstValue values)
        (primitiveLocals_nonempty s hp) hname.1 hname.2.1 hname.2.2
      exact (ih (bindLocal s name (firstValue values)) values.tail
        (primitiveLocals_of_frames _ _ hb hp) (fun x hx => hn x (by simp [hx]))).trans hb

theorem primitiveLocals_push (s : Store n) (hp : PrimitiveLocals s) :
    PrimitiveLocals (pushScope s) := by
  simpa [PrimitiveLocals, pushScope, lookupLocal, lookupFrame] using hp

theorem Result.pure_frames (s t : Store n) (v : α)
    (h : protectedFrames t.locals = protectedFrames s.locals) :
    Result s (some (v, t)) (some (v, t)) :=
  ⟨rfl, by intro r hr; cases hr; exact h⟩

theorem Result.pop {s : Store n} {a b : Option (α × Store n)}
    (h : Result (pushScope s) a b) :
    Result s (a.bind (fun r => some (r.1, popScope r.2)))
      (b.bind (fun r => some (r.1, popScope r.2))) := by
  rcases h with ⟨he, hp⟩
  subst b
  cases ha : a with
  | none => exact Result.none s
  | some r =>
      apply Result.pure_frames
      exact protectedFrames_pop (hp r ha)

private theorem safe_exec_pair (a b : StoreCallback n) (fuel : Nat) :
    (∀ ss s, (∀ st ∈ ss, SafeStmt st) → PrimitiveLocals s →
      Result s (execWithCallback a fuel ss s) (execWithCallback b fuel ss s)) ∧
    (∀ st s, SafeStmt st → PrimitiveLocals s →
      Result s (execStmtWithCallback a fuel st s) (execStmtWithCallback b fuel st s)) := by
  induction fuel with
  | zero => exact ⟨fun _ s _ _ => Result.none s, fun _ s _ _ => Result.none s⟩
  | succ fuel ih =>
      constructor
      · intro ss s hs hp
        cases ss with
        | nil => exact Result.pure _ _
        | cons st ss =>
            have h₁ := ih.2 st s (hs st (by simp)) hp
            apply h₁.bind
            intro r hr
            rcases r with ⟨flow, t⟩
            cases flow with
            | next =>
                exact ih.1 ss t (fun x hx => hs x (by simp [hx]))
                  (h₁.primitiveLocals hp hr)
            | returned values => exact Result.pure _ _
      · intro st s hs hp
        cases hs with
        | @localBind names values hn hv =>
            have h₁ := safe_evalList a b fuel values s hv hp
            apply h₁.bind
            intro r hr
            exact Result.pure_frames _ _ _
              (protectedFrames_bindLocals r.2 names r.1 (h₁.primitiveLocals hp hr) hn)
        | @assignField base key value hb hv =>
            have h₁ := safe_eval a b fuel base s hb hp
            apply h₁.bind
            intro r hr
            apply (safe_eval a b fuel value r.2 hv (h₁.primitiveLocals hp hr)).bind
            intro t _
            exact Result.refl_of_locals _ _ (by
              intro out ho
              simp only [bind, pure, Option.bind_eq_some_iff, Option.some.injEq] at ho
              obtain ⟨u, hu, rfl⟩ := ho
              exact setField_locals _ _ _ _ _ hu)
        | invoke he =>
            apply (safe_eval a b fuel _ s he hp).bind
            intro r _
            exact Result.pure _ _
        | @branch c body hc hb =>
            have h₁ := safe_eval a b fuel c s hc hp
            apply h₁.bind
            intro r hr
            rcases r with ⟨values, t⟩
            dsimp only
            split
            · exact (ih.1 body (pushScope t) hb
                (primitiveLocals_push _ (h₁.primitiveLocals hp hr))).pop
            · exact Result.pure _ _
        | ret hv =>
            apply (safe_evalList a b fuel _ s hv hp).bind
            intro r _
            exact Result.pure _ _

theorem safe_exec (a b : StoreCallback n) (fuel : Nat) (ss : List Stmt) (s : Store n)
    (hs : ∀ st ∈ ss, SafeStmt st) (hp : PrimitiveLocals s) :
    Result s (execWithCallback a fuel ss s) (execWithCallback b fuel ss s) :=
  (safe_exec_pair a b fuel).1 ss s hs hp

theorem safe_execStmt (a b : StoreCallback n) (fuel : Nat) (st : Stmt) (s : Store n)
    (hs : SafeStmt st) (hp : PrimitiveLocals s) :
    Result s (execStmtWithCallback a fuel st s) (execStmtWithCallback b fuel st s) :=
  (safe_exec_pair a b fuel).2 st s hs hp

end CallbackSafety

end AdamW.Lua
