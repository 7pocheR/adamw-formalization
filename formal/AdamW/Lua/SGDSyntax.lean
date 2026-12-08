import AdamW.Lua.SGDEntry
import AdamW.Lua.SGDExpressions
import AdamW.Lua.FunctionChunk

/-! Complete syntax for the published SGD function. This is certificate data;
only the independent full-source checking theorems establish its source origin. -/

namespace AdamW.Lua
namespace SGDSyntax

def name := Expr.name
def number := Expr.number
def config (key : String) : Expr := .field (.name "config") key
def state (key : String) : Expr := .field (.name "state") key
def callTensor : Expr := .call (.field (.name "torch") "Tensor") []
def shapedTensor (like shape : Expr) : Expr :=
  .method (.method callTensor .typeAs [like]) .resizeAs [shape]
def tensorCopy (like shape source : Expr) : Expr :=
  .method (shapedTensor like shape) .copy [source]

def decayStatement : Stmt :=
  .branch (.paren (.binary .eq (config "sgd_type") (number "0"))) [
    .branchElseIf (.binary .ne (name "wd") (number "0")) [
      .invoke (.method (name "dfdx") .add [name "wd", name "x"])
    ] (.branch (name "wds") [
      .branch (.logicalNot (state "decayParameters")) [
        .assignField (name "state") "decayParameters" (shapedTensor (name "x") (name "dfdx"))],
      .invoke (.method (.method (state "decayParameters") .copy [name "wds"]) .cmul [name "x"]),
      .invoke (.method (name "dfdx") .add [state "decayParameters"])])]

def momentumStatement : Stmt :=
  .branch (.binary .ne (name "mom") (number "0")) [
    .branchElse (.logicalNot (state "dfdx")) [
      .assignField (name "state") "dfdx" (tensorCopy (name "dfdx") (name "dfdx") (name "dfdx"))
    ] [
      .invoke (.method (.method (state "dfdx") .mul [name "mom"]) .add
        [.binary .sub (number "1") (name "damp"), name "dfdx"])],
    .branchElse (name "nesterov") [
      .invoke (.method (name "dfdx") .add [name "mom", state "dfdx"])
    ] [.assignLocal "dfdx" (state "dfdx")]]

def updateStatement : Stmt :=
  .branchElse (name "lrs") [
    .branch (.logicalNot (state "deltaParameters")) [
      .assignField (name "state") "deltaParameters" (shapedTensor (name "x") (name "dfdx"))],
    .invoke (.method (.method (state "deltaParameters") .copy [name "lrs"]) .cmul [name "dfdx"]),
    .invoke (.method (name "x") .add [.neg (name "clr"), state "deltaParameters"])
  ] [.invoke (.method (name "x") .add [.neg (name "clr"), name "dfdx"])]

def decoupledStatement : Stmt :=
  .branch (.paren (.binary .eq (config "sgd_type") (number "1"))) [
    .localBind ["wdcur"] [.binary .orElse (config "weightDecaycurrent") (number "0")],
    .invoke (.method (name "x") .add [.neg (name "wdcur"), name "xold"])]

def suffix : List Stmt := [
  SGDExpressions.assertionStatement,
  .localBind ["fx", "dfdx"] [.call (name "opfunc") [name "x"]],
  decayStatement,
  momentumStatement,
  .localBind ["clr"] [.binary .div (name "lr")
    (.paren (.binary .add (number "1") (.binary .mul (name "nevals") (name "lrd"))))],
  .localBind ["xold"] [tensorCopy (name "x") (name "x") (name "x")],
  updateStatement,
  decoupledStatement,
  .assignField (name "state") "evalCounter" (.binary .add (state "evalCounter") (number "1")),
  .ret [name "x", .table [name "fx"]]]

def sgdFunction : Function := SGDEntry.functionWithSuffix suffix
def sgdChunk : FunctionChunk := ⟨1, sgdFunction⟩

theorem full_body_length : sgdFunction.body.length = 22 := rfl
theorem entry_is_initial_segment : sgdFunction.body.take 12 = SGDEntry.statements := rfl
theorem suffix_is_remaining_segment : sgdFunction.body.drop 12 = suffix := rfl
theorem leading_semicolon_retained : sgdChunk.tokens.head? = some ";" := rfl

theorem sgdFunction_valid : sgdFunction.valid = true := by cbv

end SGDSyntax
end AdamW.Lua
