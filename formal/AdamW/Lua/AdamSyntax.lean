import AdamW.Lua.AdamSource

namespace AdamW.Lua

namespace AdamSyntax

def v := Expr.name
def num := Expr.number
def field (base key : String) := Expr.field (v base) key
def add := Expr.binary .add
def sub := Expr.binary .sub
def mul := Expr.binary .mul
def div := Expr.binary .div
def pow := Expr.binary .pow
def fallback := Expr.binary .orElse
def bind (name : String) (e : Expr) := Stmt.localBind [name] [e]

def prologue : List Stmt := [
  bind "config" (fallback (v "config") (.table [])),
  bind "state" (fallback (v "state") (v "config")),
  bind "lr" (fallback (field "config" "learningRate") (num "0.001")),
  bind "lrd" (fallback (field "config" "learningRateDecay") (num "0")),
  bind "beta1" (fallback (field "config" "beta1") (num "0.9")),
  bind "beta2" (fallback (field "config" "beta2") (num "0.999")),
  bind "epsilon" (fallback (field "config" "epsilon") (num "1e-8")),
  bind "wd" (fallback (field "config" "weightDecay") (num "0")),
  .localBind ["fx", "dfdx"] [.call (v "opfunc") [v "x"]]]

def coupledBranch : Stmt :=
  .branch (.paren (.binary .eq (field "config" "adam_type") (num "0"))) [
    .branch (.binary .ne (v "wd") (num "0")) [
      .invoke (.method (v "dfdx") .add [v "wd", v "x"])]]

def newZeros : Expr :=
  .method (.call (field "x" "new") [.method (v "dfdx") .size []]) .zero []

def initialization : List Stmt := [
  .assignField (v "state") "t" (fallback (field "state" "t") (num "0")),
  .assignField (v "state") "m" (fallback (field "state" "m") newZeros),
  .assignField (v "state") "v" (fallback (field "state" "v") newZeros),
  .assignField (v "state") "denom" (fallback (field "state" "denom") newZeros)]

def updates : List Stmt := [
  bind "clr" (div (v "lr") (.paren (add (num "1")
    (mul (field "state" "t") (v "lrd"))))),
  .assignField (v "state") "t" (add (field "state" "t") (num "1")),
  .invoke (.method (.method (field "state" "m") .mul [v "beta1"])
    .add [sub (num "1") (v "beta1"), v "dfdx"]),
  .invoke (.method (.method (field "state" "v") .mul [v "beta2"])
    .addcmul [sub (num "1") (v "beta2"), v "dfdx", v "dfdx"]),
  .invoke (.method (.method (.method (field "state" "denom") .copy
    [field "state" "v"]) .sqrt []) .add [v "epsilon"]),
  bind "biasCorrection1" (sub (num "1") (pow (v "beta1") (field "state" "t"))),
  bind "biasCorrection2" (sub (num "1") (pow (v "beta2") (field "state" "t"))),
  bind "stepSize" (div (mul (v "clr") (.call (field "math" "sqrt")
    [v "biasCorrection2"])) (v "biasCorrection1")),
  bind "xold" (.method (.method (.method (.call (field "torch" "Tensor") [])
    .typeAs [v "x"]) .resizeAs [v "x"]) .copy [v "x"]),
  .invoke (.method (v "x") .addcdiv [.neg (v "stepSize"), field "state" "m",
    field "state" "denom"])]

def decoupledBranch : Stmt :=
  .branch (.paren (.binary .gt (field "config" "adam_type") (num "0"))) [
    bind "wdcur" (fallback (field "config" "weightDecaycurrent") (num "0")),
    .invoke (.method (v "x") .add [.neg (v "wdcur"), v "xold"])]

end AdamSyntax

def adamFunction : Function :=
  ⟨["optim", "adam"], ["opfunc", "x", "config", "state"],
    AdamSyntax.prologue ++ [AdamSyntax.coupledBranch] ++ AdamSyntax.initialization ++
    AdamSyntax.updates ++ [AdamSyntax.decoupledBranch, .ret [.name "x", .table [.name "fx"]]]⟩

set_option cbv.warning false in
set_option cbv.maxSteps 8000000 in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem adamFunction_valid : adamFunction.valid = true := by decide_cbv

end AdamW.Lua
