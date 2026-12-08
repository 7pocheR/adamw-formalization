import AdamW.Lua.Syntax
import AdamW.Optimizer
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Concrete real-array semantics for the supported Lua subset. Numeric scalar
and tensor values are different sorts. This is not a floating-point or Torch
kernel specification. Unallocated/uninitialized storage and invalid calls fail. -/

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

inductive Builtin where
  | callback | squareRoot | newTensor | emptyTensor | assertion
  deriving DecidableEq

inductive Value where
  | nil
  | boolean (b : Bool)
  | number (x : ℝ)
  | string (contents : String)
  | tableRef (address : Nat)
  | tensorRef (address : Nat)
  | shape
  | builtin (f : Builtin)
  | mathLib | torchLib

def Value.truthy : Value → Bool
  | .nil | .boolean false => false
  | _ => true

@[simp] theorem zero_truthy : Value.truthy (.number 0) = true := rfl

inductive Key where
  | name (s : String)
  | index (i : Nat)
  deriving DecidableEq

structure TensorCell (n : Nat) where
  shaped : Bool
  data : Option (Vec n)

structure Store (n : Nat) where
  locals : List (List (String × Value))
  tables : Nat → Key → Value
  nextTable : Nat
  tensors : Nat → TensorCell n
  nextTensor : Nat

def lookupFrame : List (String × Value) → String → Option Value
  | [], _ => none
  | (k, v) :: rest, name => if k = name then some v else lookupFrame rest name

def lookupLocal : List (List (String × Value)) → String → Value
  | [], _ => .nil
  | frame :: rest, name => (lookupFrame frame name).getD (lookupLocal rest name)

def bindLocal (s : Store n) (name : String) (value : Value) : Store n :=
  { s with locals := match s.locals with
      | [] => [[(name, value)]]
      | frame :: rest => ((name, value) :: frame) :: rest }

/-- Replace the first existing binding, including an existing nil value.
Unknown names fail instead of silently creating a global. -/
def replaceFrame : List (String × Value) → String → Value →
    Option (List (String × Value))
  | [], _, _ => none
  | (key, old) :: rest, name, value =>
      if key = name then some ((key, value) :: rest)
      else (replaceFrame rest name value).map ((key, old) :: ·)

def assignFrames : List (List (String × Value)) → String → Value →
    Option (List (List (String × Value)))
  | [], _, _ => none
  | frame :: rest, name, value =>
      match replaceFrame frame name value with
      | some frame => some (frame :: rest)
      | none => (assignFrames rest name value).map (frame :: ·)

def assignLocal (s : Store n) (name : String) (value : Value) : Option (Store n) :=
  (assignFrames s.locals name value).map (fun frames => {s with locals := frames})

def firstValue (vs : List Value) : Value := vs.headD .nil

def bindLocals : Store n → List String → List Value → Store n
  | s, [], _ => s
  | s, name :: names, vs => bindLocals (bindLocal s name (firstValue vs)) names vs.tail

def pushScope (s : Store n) : Store n := {s with locals := [] :: s.locals}
def popScope (s : Store n) : Store n := {s with locals := s.locals.tail}

def allocTensor (s : Store n) (cell : TensorCell n) : Value × Store n :=
  (.tensorRef s.nextTensor,
    {s with tensors := (_root_.Function.update s.tensors s.nextTensor cell)
            nextTensor := s.nextTensor + 1})

def allocTable (s : Store n) (values : List Value) : Value × Store n :=
  (.tableRef s.nextTable,
    {s with tables := (_root_.Function.update s.tables s.nextTable (fun k => match k with
      | .name _ => .nil
      | .index i => if i = 0 then .nil else values[i - 1]?.getD .nil))
            nextTable := s.nextTable + 1})

def readTensor (s : Store n) (ref : Nat) : Option (Vec n) :=
  if ref < s.nextTensor && (s.tensors ref).shaped then (s.tensors ref).data else none

def writeTensor (s : Store n) (ref : Nat) (v : Vec n) : Option (Value × Store n) :=
  if ref < s.nextTensor && (s.tensors ref).shaped then
    some (.tensorRef ref, {s with tensors := Function.update s.tensors ref ⟨true, some v⟩})
  else none

def getField (s : Store n) (base : Value) (key : String) : Option Value :=
  match base with
  | .tableRef ref => if ref < s.nextTable then some (s.tables ref (.name key)) else none
  | .tensorRef ref => if ref < s.nextTensor && key == "new"
      then some (.builtin .newTensor) else none
  | .mathLib => if key = "sqrt" then some (.builtin .squareRoot) else none
  | .torchLib => if key = "Tensor" then some (.builtin .emptyTensor) else none
  | _ => none

def setField (s : Store n) (base : Value) (key : String) (v : Value) : Option (Store n) :=
  match base with
  | .tableRef ref => if ref < s.nextTable then
      some {s with tables := (_root_.Function.update s.tables ref
        (_root_.Function.update (s.tables ref) (.name key) v))} else none
  | _ => none

@[simp] theorem setField_same (s : Store n) (ref : Nat) (key : String)
    (h : ref < s.nextTable) :
    setField s (.tableRef ref) key (s.tables ref (.name key)) = some s := by
  simp [setField, h]

def valueEq : Value → Value → Bool
  | .nil, .nil | .shape, .shape | .mathLib, .mathLib | .torchLib, .torchLib => true
  | .boolean a, .boolean b => a == b
  | .number a, .number b => decide (a = b)
  | .string a, .string b => a == b
  | .tableRef a, .tableRef b | .tensorRef a, .tensorRef b => a == b
  | .builtin a, .builtin b => a == b
  | _, _ => false

def binary (op : BinOp) (a b : Value) : Option Value :=
  match op, a, b with
  | .eq, a, b => some (.boolean (valueEq a b))
  | .ne, a, b => some (.boolean (!(valueEq a b)))
  | .gt, .number a, .number b => some (.boolean (decide (b < a)))
  | .add, .number a, .number b => some (.number (a + b))
  | .sub, .number a, .number b => some (.number (a - b))
  | .mul, .number a, .number b => some (.number (a * b))
  | .div, .number a, .number b => some (.number (a / b))
  | .pow, .number a, .number b => some (.number (Real.rpow a b))
  | _, _, _ => none

/-- Callback data are supplied at the point of evaluation. A fresh gradient
tensor prevents an unstated storage alias with the parameter or moment arrays. -/
def callBuiltin (callback : Vec n → ℝ × Vec n) (s : Store n)
    (callee : Value) (args : List Value) : Option (List Value × Store n) := do
  match callee, args with
  | .builtin .callback, [.tensorRef ref] =>
      let x ← readTensor s ref
      let (fx, gradient) := callback x
      let (tensor, s) := allocTensor s ⟨true, some gradient⟩
      pure ([.number fx, tensor], s)
  | .builtin .assertion, args =>
      if (firstValue args).truthy then pure (args, s) else none
  | .builtin .squareRoot, [.number x] => pure ([.number (Real.sqrt x)], s)
  | .builtin .newTensor, [.shape] =>
      let (v, s) := allocTensor s ⟨true, none⟩
      pure ([v], s)
  | .builtin .emptyTensor, [] =>
      let (v, s) := allocTensor s ⟨false, none⟩
      pure ([v], s)
  | _, _ => none

/-- Scalar-to-tensor conversion is the identity over reals. A machine
interpretation must replace this by the specified format conversion. -/
def scalarToTensor (x : ℝ) : ℝ := x

def callMethod (s : Store n) (receiver : Value) (method : Method)
    (args : List Value) : Option (Value × Store n) := do
  let .tensorRef ref := receiver | none
  if !(ref < s.nextTensor) then none else
    match method, args with
    | .size, [] => if (s.tensors ref).shaped then some (.shape, s) else none
    | .typeAs, [.tensorRef other] =>
        if other < s.nextTensor then some (receiver, s) else none
    | .resizeAs, [.tensorRef other] =>
        if other < s.nextTensor && (s.tensors other).shaped then
          some (receiver, {s with tensors := (_root_.Function.update s.tensors ref
            ⟨true, if (s.tensors ref).shaped then (s.tensors ref).data else none⟩)})
        else none
    | .zero, [] => writeTensor s ref (fun _ => 0)
    | .copy, [.tensorRef other] => do
        let x ← readTensor s other
        writeTensor s ref x
    | .sqrt, [] => do
        let x ← readTensor s ref
        writeTensor s ref (fun i => Real.sqrt (x i))
    | .mul, [.number c] => do
        let x ← readTensor s ref
        writeTensor s ref (fun i => scalarToTensor c * x i)
    | .cmul, [.tensorRef other] => do
        let x ← readTensor s ref
        let y ← readTensor s other
        writeTensor s ref (fun i => x i * y i)
    | .add, [.number c] => do
        let x ← readTensor s ref
        writeTensor s ref (fun i => x i + scalarToTensor c)
    | .add, [.tensorRef other] => do
        let x ← readTensor s ref
        let y ← readTensor s other
        writeTensor s ref (fun i => x i + y i)
    | .add, [.number c, .tensorRef other] => do
        let x ← readTensor s ref
        let y ← readTensor s other
        writeTensor s ref (fun i => x i + scalarToTensor c * y i)
    | .addcmul, [.number c, .tensorRef yref, .tensorRef zref] => do
        let x ← readTensor s ref
        let y ← readTensor s yref
        let z ← readTensor s zref
        writeTensor s ref (fun i => x i + scalarToTensor c * y i * z i)
    | .addcdiv, [.number c, .tensorRef yref, .tensorRef zref] => do
        let x ← readTensor s ref
        let y ← readTensor s yref
        let z ← readTensor s zref
        writeTensor s ref (fun i => x i + scalarToTensor c * y i / z i)
    | _, _ => none

mutual
def eval (callback : Vec n → ℝ × Vec n) : Nat → Expr → Store n →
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
        let (values, s) ← evalList callback fuel entries s
        let (v, s) := allocTable s values
        pure ([v], s)
    | .field e key =>
        let (values, s) ← eval callback fuel e s
        let v ← getField s (firstValue values) key
        pure ([v], s)
    | .paren e =>
        let (values, s) ← eval callback fuel e s
        pure ([firstValue values], s)
    | .neg e =>
        let (values, s) ← eval callback fuel e s
        let .number x := firstValue values | none
        pure ([.number (-x)], s)
    | .logicalNot e =>
        let (values, s) ← eval callback fuel e s
        pure ([.boolean (!(firstValue values).truthy)], s)
    | .binary .orElse a b =>
        let (values, s) ← eval callback fuel a s
        if (firstValue values).truthy then pure ([firstValue values], s) else do
          let (values, s) ← eval callback fuel b s
          pure ([firstValue values], s)
    | .binary .andThen a b =>
        let (values, s) ← eval callback fuel a s
        if (firstValue values).truthy then do
          let (values, s) ← eval callback fuel b s
          pure ([firstValue values], s)
        else pure ([firstValue values], s)
    | .binary op a b =>
        let (va, s) ← eval callback fuel a s
        let (vb, s) ← eval callback fuel b s
        let v ← binary op (firstValue va) (firstValue vb)
        pure ([v], s)
    | .call f args =>
        let (callee, s) ← eval callback fuel f s
        let (args, s) ← evalList callback fuel args s
        callBuiltin callback s (firstValue callee) args
    | .method e m args =>
        let (receiver, s) ← eval callback fuel e s
        let (args, s) ← evalList callback fuel args s
        let (v, s) ← callMethod s (firstValue receiver) m args
        pure ([v], s)

def evalList (callback : Vec n → ℝ × Vec n) : Nat → List Expr → Store n →
    Option (List Value × Store n)
  | 0, _, _ => none
  | _ + 1, [], s => some ([], s)
  | fuel + 1, e :: rest, s => do
      let (values, s) ← eval callback fuel e s
      if rest.isEmpty then pure (values, s) else do
        let (tail, s) ← evalList callback fuel rest s
        pure (firstValue values :: tail, s)
end

inductive Flow where
  | next
  | returned (values : List Value)

mutual
def exec (callback : Vec n → ℝ × Vec n) : Nat → List Stmt → Store n →
    Option (Flow × Store n)
  | 0, _, _ => none
  | _ + 1, [], s => some (.next, s)
  | fuel + 1, statement :: rest, s => do
      let (flow, s) ← execStmt callback fuel statement s
      match flow with
      | .next => exec callback fuel rest s
      | .returned values => pure (.returned values, s)

def execStmt (callback : Vec n → ℝ × Vec n) : Nat → Stmt → Store n →
    Option (Flow × Store n)
  | 0, _, _ => none
  | fuel + 1, statement, s => do
      match statement with
      | .localBind names values =>
          let (values, s) ← evalList callback fuel values s
          pure (.next, bindLocals s names values)
      | .assignLocal name value =>
          let (values, s) ← eval callback fuel value s
          let s ← assignLocal s name (firstValue values)
          pure (.next, s)
      | .assignField base key value =>
          let (bases, s) ← eval callback fuel base s
          let (values, s) ← eval callback fuel value s
          let s ← setField s (firstValue bases) key (firstValue values)
          pure (.next, s)
      | .invoke e =>
          let (_, s) ← eval callback fuel e s
          pure (.next, s)
      | .branch c body =>
          let (condition, s) ← eval callback fuel c s
          if (firstValue condition).truthy then do
            let (flow, s) ← exec callback fuel body (pushScope s)
            pure (flow, popScope s)
          else pure (.next, s)
      | .branchElse c body alternative =>
          let (condition, s) ← eval callback fuel c s
          let (flow, s) ← exec callback fuel
            (if (firstValue condition).truthy then body else alternative) (pushScope s)
          pure (flow, popScope s)
      | .branchElseIf c body alternative =>
          let (condition, s) ← eval callback fuel c s
          if (firstValue condition).truthy then do
            let (flow, s) ← exec callback fuel body (pushScope s)
            pure (flow, popScope s)
          else execStmt callback fuel alternative s
      | .ret values =>
          let (values, s) ← evalList callback fuel values s
          pure (.returned values, s)
end

/-- Source checking is independent of real execution. A rejected certificate
has no execution through this entry point. Fuel exhaustion is also failure. -/
def runSource (callback : Vec n → ℝ × Vec n) (fuel : Nat) (source : String)
    (certificate : Function) (s : Store n) : Option (Flow × Store n) :=
  if checkSource source certificate then exec callback fuel certificate.body s else none

/-- Interpretation obtained from source parsing, without a supplied certificate.
This remains an exact-real, fuel-relative interpretation of a function body
in a supplied entry store, not LuaJIT execution or argument binding. -/
def interpretSource (callback : Vec n → ℝ × Vec n) (fuel : Nat) (source : String)
    (s : Store n) : Option (Flow × Store n) :=
  (parseSource source).bind (fun f => exec callback fuel f.body s)

theorem runSource_eq_interpretSource (callback : Vec n → ℝ × Vec n)
    (fuel : Nat) (source : String) (f : Function) (s : Store n)
    (h : checkSource source f = true) :
    runSource callback fuel source f s = interpretSource callback fuel source s := by
  simp [runSource, interpretSource, h, checkSource_parses h]

theorem accepted_execution_unique (callback : Vec n → ℝ × Vec n)
    (fuel : Nat) (source : String) (f g : Function) (s : Store n)
    (hf : checkSource source f = true) (hg : checkSource source g = true) :
    exec callback fuel f.body s = exec callback fuel g.body s := by
  rw [accepted_certificate_unique hf hg]

theorem runSource_certificate_independent (callback : Vec n → ℝ × Vec n)
    (fuel : Nat) (source : String) (f g : Function) (s : Store n)
    (hf : checkSource source f = true) (hg : checkSource source g = true) :
    runSource callback fuel source f s = runSource callback fuel source g s := by
  rw [runSource_eq_interpretSource callback fuel source f s hf,
    runSource_eq_interpretSource callback fuel source g s hg]

theorem exec_append (callback : Vec n → ℝ × Vec n) (front back : List Stmt)
    (fuel : Nat) (s out : Store n) (h : exec callback fuel front s = some (.next, out)) :
    exec callback fuel (front ++ back) s =
      exec callback (fuel - front.length) back out := by
  induction front generalizing fuel s with
  | nil =>
      cases fuel with
      | zero => simp [exec] at h
      | succ fuel =>
          simp only [exec, Option.some.injEq, Prod.mk.injEq, true_and] at h
          subst out
          simp
  | cons statement rest ih =>
      cases fuel with
      | zero => simp [exec] at h
      | succ fuel =>
          cases hs : execStmt callback fuel statement s with
          | none => simp [exec, hs] at h
          | some result =>
              rcases result with ⟨flow, middle⟩
              cases flow with
              | returned values => simp [exec, hs] at h
              | next =>
                  simp only [exec, hs] at h
                  simpa [exec, hs] using ih fuel middle h

theorem local_shadowing (s : Store n) (name : String) (v : Value) :
    lookupLocal (bindLocal s name v).locals name = v := by
  cases h : s.locals <;> simp [bindLocal, h, lookupLocal, lookupFrame]

theorem table_alias_write (s : Store n) (ref : Nat) (key : String) (v : Value)
    (h : ref < s.nextTable) :
    (setField s (.tableRef ref) key v).bind
      (fun out => getField out (.tableRef ref) key) = some v := by
  simp [setField, getField, h]

theorem unsupported_call_fails (callback : Vec n → ℝ × Vec n)
    (s : Store n) (args : List Value) : callBuiltin callback s .nil args = none := by
  cases args <;> rfl

theorem runSource_of_accepted (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (source : String) (f : Function) (s : Store n) (h : checkSource source f = true) :
    runSource callback fuel source f s = exec callback fuel f.body s := by
  simp [runSource, h]

theorem runSource_of_rejected (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (source : String) (f : Function) (s : Store n) (h : checkSource source f = false) :
    runSource callback fuel source f s = none := by
  simp [runSource, h]

end AdamW.Lua
