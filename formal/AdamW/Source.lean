import AdamW.Optimizer

/-! Explicit scalar syntax and real semantics for the released Adam update.
The syntactic connection to Lua and machine semantics remain separate obligations. -/

noncomputable section

namespace AdamW.Source

variable {R : Type*} {n : ℕ}

inductive Variable where
  | param | gradient | first | second | beta1 | beta2 | epsilon | rate | rateDecay
  | decay | decayCurrent | currentRate | denominator | correction1 | correction2
  | stepSize | oldParam
  deriving DecidableEq, Repr

inductive Expr where
  | constant : ℚ → Expr
  | variable : Variable → Expr
  | add : Expr → Expr → Expr
  | sub : Expr → Expr → Expr
  | mul : Expr → Expr → Expr
  | div : Expr → Expr → Expr
  | sqrt : Expr → Expr
  | pow : Expr → ℕ → Expr
  | scaledAdd : Expr → Expr → Expr → Expr
  | productAdd : Expr → Expr → Expr → Expr → Expr
  | quotientAdd : Expr → Expr → Expr → Expr → Expr
  deriving Repr

/-- Torch's compound tensor operations are explicit primitives. Their machine
rounding behavior cannot be inferred from real arithmetic associativity. -/
structure NumericOps (R : Type*) where
  constant : ℚ → R
  add : R → R → R
  sub : R → R → R
  mul : R → R → R
  div : R → R → R
  sqrt : R → R
  pow : R → ℕ → R
  scaledAdd : R → R → R → R
  productAdd : R → R → R → R → R
  quotientAdd : R → R → R → R → R

def realOps : NumericOps ℝ where
  constant := fun q => (q : ℝ)
  add := (· + ·)
  sub := (· - ·)
  mul := (· * ·)
  div := (· / ·)
  sqrt := Real.sqrt
  pow := (· ^ ·)
  scaledAdd := fun x c y => x + c * y
  productAdd := fun x c y z => x + c * y * z
  quotientAdd := fun x c y z => x + c * y / z

def Expr.eval (ops : NumericOps R) (env : Variable → R) : Expr → R
  | .constant q => ops.constant q
  | .variable v => env v
  | .add a b => ops.add (a.eval ops env) (b.eval ops env)
  | .sub a b => ops.sub (a.eval ops env) (b.eval ops env)
  | .mul a b => ops.mul (a.eval ops env) (b.eval ops env)
  | .div a b => ops.div (a.eval ops env) (b.eval ops env)
  | .sqrt a => ops.sqrt (a.eval ops env)
  | .pow a n => ops.pow (a.eval ops env) n
  | .scaledAdd a b c => ops.scaledAdd (a.eval ops env) (b.eval ops env) (c.eval ops env)
  | .productAdd a b c d =>
      ops.productAdd (a.eval ops env) (b.eval ops env) (c.eval ops env) (d.eval ops env)
  | .quotientAdd a b c d =>
      ops.quotientAdd (a.eval ops env) (b.eval ops env) (c.eval ops env) (d.eval ops env)

structure Assignment where
  target : Variable
  value : Expr
  deriving Repr

def execute (ops : NumericOps R) : List Assignment → (Variable → R) → (Variable → R)
  | [], env => env
  | a :: rest, env => execute ops rest (Function.update env a.target (a.value.eval ops env))

open Expr Variable

/-- The fixed decoupled branch after initialization, with a supplied gradient.
The natural counter is an input to syntax construction and is incremented once.
Lua parsing and tensor alias analysis are not established by this definition. -/
def adamWProgram (oldStep : ℕ) : List Assignment :=
  [⟨currentRate, div (.variable rate)
      (add (constant 1) (mul (constant oldStep) (.variable rateDecay)))⟩,
   ⟨first, scaledAdd (mul (.variable beta1) (.variable first))
      (sub (constant 1) (.variable beta1)) (.variable gradient)⟩,
   ⟨second, productAdd (mul (.variable beta2) (.variable second))
      (sub (constant 1) (.variable beta2)) (.variable gradient) (.variable gradient)⟩,
   ⟨denominator, add (sqrt (.variable second)) (.variable epsilon)⟩,
   ⟨correction1, sub (constant 1) (pow (.variable beta1) (oldStep + 1))⟩,
   ⟨correction2, sub (constant 1) (pow (.variable beta2) (oldStep + 1))⟩,
   ⟨stepSize, div (mul (.variable currentRate) (sqrt (.variable correction2)))
      (.variable correction1)⟩,
   ⟨oldParam, .variable param⟩,
   ⟨param, quotientAdd (.variable param) (sub (constant 0) (.variable stepSize))
      (.variable first) (.variable denominator)⟩,
   ⟨param, scaledAdd (.variable param) (sub (constant 0) (.variable decayCurrent))
      (.variable oldParam)⟩]

def adamEnvironment (c : AdamConfig) (lrd wdcur : ℝ)
    (s : AdamState n) (g : Vec n) (i : Fin n) : Variable → ℝ
  | param => s.param i
  | gradient => g i
  | first => s.firstMoment i
  | second => s.secondMoment i
  | beta1 => c.beta1
  | beta2 => c.beta2
  | epsilon => c.epsilon
  | rate => c.learningRate
  | rateDecay => lrd
  | decay => c.regularization
  | decayCurrent => wdcur
  | _ => 0

/-- A correspondence theorem between sequential interpretation and the named
source-real state transition. Source extraction is not a premise or a conclusion. -/
theorem adamWProgram_param (c : AdamConfig) (lrd wdcur : ℝ)
    (s : AdamState n) (g : Vec n) (i : Fin n) :
    execute realOps (adamWProgram s.step) (adamEnvironment c lrd wdcur s g i) param =
      (sourceAdamStep c lrd wdcur true s g).param i := by
  simp [adamWProgram, execute, Expr.eval, realOps, adamEnvironment,
    sourceAdamStep, sourceAdamDirection, firstMomentUpdate, secondMomentUpdate,
    pow_two, mul_assoc, sub_eq_add_neg, div_eq_mul_inv]

theorem adamWProgram_first (c : AdamConfig) (lrd wdcur : ℝ)
    (s : AdamState n) (g : Vec n) (i : Fin n) :
    execute realOps (adamWProgram s.step) (adamEnvironment c lrd wdcur s g i) first =
      (sourceAdamStep c lrd wdcur true s g).firstMoment i := by
  simp [adamWProgram, execute, Expr.eval, realOps, adamEnvironment,
    sourceAdamStep, firstMomentUpdate]

theorem adamWProgram_second (c : AdamConfig) (lrd wdcur : ℝ)
    (s : AdamState n) (g : Vec n) (i : Fin n) :
    execute realOps (adamWProgram s.step) (adamEnvironment c lrd wdcur s g i) second =
      (sourceAdamStep c lrd wdcur true s g).secondMoment i := by
  simp [adamWProgram, execute, Expr.eval, realOps, adamEnvironment,
    sourceAdamStep, secondMomentUpdate, pow_two, mul_assoc]

end AdamW.Source
