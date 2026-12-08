import Mathlib.Data.Rat.Defs
import Mathlib.Tactic
import Mathlib.Util.CompileInductive

/-! A source certificate for a restricted Lua grammar. The certificate supplies
syntax, not semantics or a source-equivalence proof. All source characters are
consumed by the lexer, including comments. -/

namespace AdamW.Lua

def identifierStart (c : Char) : Bool := c.isAlpha || c == '_'
def identifierRest (c : Char) : Bool := identifierStart c || c.isDigit

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => identifierStart c && cs.all identifierRest &&
      !( ["and", "break", "do", "else", "elseif", "end", "false", "for",
          "function", "if", "in", "local", "nil", "not", "or", "repeat",
          "return", "then", "true", "until", "while"].contains s)

def digitsValue (cs : List Char) : Option Nat :=
  if cs.isEmpty || !(cs.all Char.isDigit) then none
  else some (cs.foldl (fun n c => 10 * n + (c.toNat - '0'.toNat)) 0)

/-- Decimal/scientific literals denote exact rationals in the real interpretation. -/
def decimal (s : String) : Option ℚ := do
  let cs := s.toList
  let ds := cs.takeWhile Char.isDigit
  let whole ← digitsValue ds
  let rest := cs.drop ds.length
  let (mantissa, rest) ← match rest with
    | '.' :: xs => do
      let fs := xs.takeWhile Char.isDigit
      let frac ← digitsValue fs
      pure ((whole : ℚ) + frac / (10 : ℚ) ^ fs.length, xs.drop fs.length)
    | xs => pure ((whole : ℚ), xs)
  match rest with
  | [] => pure mantissa
  | e :: xs =>
    if e != 'e' && e != 'E' then none else do
      let (negative, xs) := match xs with
        | '-' :: ys => (true, ys)
        | '+' :: ys => (false, ys)
        | ys => (false, ys)
      let power ← digitsValue xs
      pure (if negative then mantissa / (10 : ℚ) ^ power else mantissa * 10 ^ power)

def scanNumber (cs : List Char) : List Char × List Char := Id.run do
  let ds := cs.takeWhile Char.isDigit
  let mut token := ds
  let mut rest := cs.drop ds.length
  match rest with
  | '.' :: xs =>
    let fs := xs.takeWhile Char.isDigit
    token := token ++ '.' :: fs
    rest := xs.drop fs.length
  | _ => pure ()
  match rest with
  | e :: xs =>
    if e == 'e' || e == 'E' then
      token := token ++ [e]
      let ys := match xs with
        | sign :: zs => if sign == '+' || sign == '-' then zs else xs
        | [] => []
      let sign := xs.take (xs.length - ys.length)
      let es := ys.takeWhile Char.isDigit
      token := token ++ sign ++ es
      rest := ys.drop es.length
  | _ => pure ()
  return (token, rest)

def skipLongComment : List Char → Option (List Char)
  | [] => none
  | ']' :: ']' :: rest => some rest
  | _ :: rest => skipLongComment rest

/-- A token's physical line is retained for LuaJIT's non-5.2 call restriction.
CRLF and LFCR count as a single newline. No token includes a newline. -/
structure Lexeme where
  text : String
  line : Nat
  deriving DecidableEq, Repr

def skipLocatedComment : Nat → List Char → Option (Nat × List Char)
  | _, [] => none
  | line, ']' :: ']' :: rest => some (line, rest)
  | line, '\r' :: '\n' :: rest | line, '\n' :: '\r' :: rest =>
      skipLocatedComment (line + 1) rest
  | line, '\r' :: rest | line, '\n' :: rest => skipLocatedComment (line + 1) rest
  | line, _ :: rest => skipLocatedComment line rest

/-- Lua's numeral scanner does not split an adjacent identifier into a new
token. This restricted decimal scanner also rejects further decimal points.
See Lua 5.1 `llex.c`, `read_numeral`. -/
def numericBoundary : List Char → Bool
  | [] => true
  | c :: _ => !(identifierRest c || c == '.')

/-- Printable ASCII in a double-quoted, no-escape string. -/
def asciiStringChar (c : Char) : Bool :=
  decide (32 ≤ c.toNat ∧ c.toNat ≤ 126) && c != '"' && c != '\\'

/-- Input begins just after the opening quote. Keep all payload characters;
stop only at the matching double quote and reject every unsupported character. -/
def scanAsciiString : List Char → Option (List Char × List Char)
  | [] => none
  | '"' :: rest => some ([], rest)
  | c :: rest => do
      if !asciiStringChar c then none else
        let (payload, suffix) ← scanAsciiString rest
        pure (c :: payload, suffix)

/-- Printable no-escape ASCII, excluding the selected delimiter. The legacy
double-quote scanner above is unchanged. -/
def asciiQuotedStringChar (quote c : Char) : Bool :=
  decide (32 ≤ c.toNat ∧ c.toNat ≤ 126) && c != quote && c != '\\'

def scanQuotedAscii (quote : Char) : List Char → Option (List Char × List Char)
  | [] => none
  | c :: rest =>
      if c = quote then some ([], rest)
      else if !asciiQuotedStringChar quote c then none else do
        let (payload, suffix) ← scanQuotedAscii quote rest
        pure (c :: payload, suffix)

def decodeAsciiString (literal : String) : Option String := do
  match literal.toList with
  | '"' :: rest =>
      let (payload, suffix) ← scanAsciiString rest
      if suffix.isEmpty then some (String.ofList payload) else none
  | '\'' :: rest =>
      let (payload, suffix) ← scanQuotedAscii '\'' rest
      if suffix.isEmpty then some (String.ofList payload) else none
  | _ => none

def lexLocatedAux (fuel : Nat) : Nat → List Char → Option (List Lexeme) :=
  Nat.rec (fun _ _ => none) (fun _ recurse line chars => match chars with
  | [] => some []
  | '-' :: '-' :: '[' :: '[' :: rest => do
      let (line, rest) ← skipLocatedComment line rest
      recurse line rest
  | '-' :: '-' :: '[' :: _ => none
  | '-' :: '-' :: rest =>
      recurse line (rest.dropWhile (fun c => c != '\n' && c != '\r'))
  | '\r' :: '\n' :: rest | '\n' :: '\r' :: rest => recurse (line + 1) rest
  | '\r' :: rest | '\n' :: rest => recurse (line + 1) rest
  | '"' :: cs => do
      let (payload, suffix) ← scanAsciiString cs
      let rest ← recurse line suffix
      pure (⟨String.ofList (['"'] ++ payload ++ ['"']), line⟩ :: rest)
  | '\'' :: cs => do
      let (payload, suffix) ← scanQuotedAscii '\'' cs
      let rest ← recurse line suffix
      pure (⟨String.ofList (['\''] ++ payload ++ ['\'']), line⟩ :: rest)
  | c :: cs => do
      if [' ', '\t'].contains c then recurse line cs
      else if identifierStart c then
        let tail := cs.takeWhile identifierRest
        let rest ← recurse line (cs.drop tail.length)
        pure (⟨String.ofList (c :: tail), line⟩ :: rest)
      else if c.isDigit then
        let (number, suffix) := scanNumber (c :: cs)
        let token := String.ofList number
        let _ ← decimal token
        if !numericBoundary suffix then none else
          let rest ← recurse line suffix
          pure (⟨token, line⟩ :: rest)
      else
        match c, cs with
        | '=', '=' :: rest => return ⟨"==", line⟩ :: (← recurse line rest)
        | '~', '=' :: rest => return ⟨"~=", line⟩ :: (← recurse line rest)
        | _, _ =>
          if ['(', ')', '{', '}', ',', '.', ':', ';', '=', '+', '-', '*', '/', '^', '>'].contains c
          then return ⟨String.singleton c, line⟩ :: (← recurse line cs)
          else none) fuel

def lexAux (fuel : Nat) (chars : List Char) : Option (List String) :=
  (lexLocatedAux fuel 1 chars).map (List.map Lexeme.text)

/-- This subset accepts ASCII source bytes only. Reading the byte array avoids
depending on a Unicode normalization or replacing invalid characters. -/
def sourceChars (source : String) : Option (List Char) :=
  let bytes := source.toByteArray.data.toList
  if bytes.all (fun b => b.toNat < 128) then
    some (bytes.map (fun b => Char.ofNat b.toNat))
  else none

def tokenizeLocated (source : String) : Option (List Lexeme) := do
  let chars ← sourceChars source
  lexLocatedAux (chars.length + 1) 1 chars

def tokenize (source : String) : Option (List String) :=
  (tokenizeLocated source).map (List.map Lexeme.text)

inductive BinOp where
  | orElse | andThen | eq | ne | gt | add | sub | mul | div | pow
  deriving DecidableEq, Repr

def BinOp.token : BinOp → String
  | .orElse => "or" | .andThen => "and" | .eq => "==" | .ne => "~=" | .gt => ">"
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .pow => "^"

def BinOp.precedence : BinOp → Nat
  | .orElse => 1 | .andThen => 2 | .eq | .ne | .gt => 3
  | .add | .sub => 4 | .mul | .div => 5 | .pow => 7

inductive Method where
  | size | zero | mul | cmul | add | addcmul | addcdiv | copy | sqrt | typeAs | resizeAs
  deriving DecidableEq, Repr

def Method.token : Method → String
  | .size => "size" | .zero => "zero" | .mul => "mul" | .cmul => "cmul" | .add => "add"
  | .addcmul => "addcmul" | .addcdiv => "addcdiv" | .copy => "copy"
  | .sqrt => "sqrt" | .typeAs => "typeAs" | .resizeAs => "resizeAs"

inductive Expr where
  | name (value : String)
  | number (literal : String)
  | string (literal : String)
  | nil | boolean (value : Bool)
  | table (entries : List Expr)
  | field (base : Expr) (key : String)
  | paren (inner : Expr)
  | neg (inner : Expr)
  | logicalNot (inner : Expr)
  | binary (op : BinOp) (left right : Expr)
  | call (callee : Expr) (args : List Expr)
  | method (receiver : Expr) (method : Method) (args : List Expr)
  deriving Repr

mutual
  def Expr.decEq (a b : Expr) : Decidable (a = b) := by
    cases a <;> cases b <;> try (solve | apply isFalse; intro h; cases h)
    case name.name a b => exact decidable_of_iff (a = b) (by simp)
    case number.number a b => exact decidable_of_iff (a = b) (by simp)
    case string.string a b => exact decidable_of_iff (a = b) (by simp)
    case nil.nil => exact isTrue rfl
    case boolean.boolean a b => exact decidable_of_iff (a = b) (by simp)
    case table.table a b =>
      letI := Expr.listDecEq a b
      exact decidable_of_iff (a = b) (by simp)
    case field.field a k b l =>
      letI := Expr.decEq a b
      exact decidable_of_iff (a = b ∧ k = l) (by simp)
    case paren.paren a b =>
      letI := Expr.decEq a b
      exact decidable_of_iff (a = b) (by simp)
    case neg.neg a b =>
      letI := Expr.decEq a b
      exact decidable_of_iff (a = b) (by simp)
    case logicalNot.logicalNot a b =>
      letI := Expr.decEq a b
      exact decidable_of_iff (a = b) (by simp)
    case binary.binary op a b oq c d =>
      letI := Expr.decEq a c
      letI := Expr.decEq b d
      exact decidable_of_iff (op = oq ∧ a = c ∧ b = d) (by simp)
    case call.call a xs b ys =>
      letI := Expr.decEq a b
      letI := Expr.listDecEq xs ys
      exact decidable_of_iff (a = b ∧ xs = ys) (by simp)
    case method.method a m xs b k ys =>
      letI := Expr.decEq a b
      letI := Expr.listDecEq xs ys
      exact decidable_of_iff (a = b ∧ m = k ∧ xs = ys) (by simp)
  termination_by sizeOf a

  def Expr.listDecEq (xs ys : List Expr) : Decidable (xs = ys) := by
    cases xs with
    | nil => cases ys with
      | nil => exact isTrue rfl
      | cons b bs => exact isFalse (by intro h; cases h)
    | cons a as => cases ys with
      | nil => exact isFalse (by intro h; cases h)
      | cons b bs =>
        letI := Expr.decEq a b
        letI := Expr.listDecEq as bs
        exact decidable_of_iff (a = b ∧ as = bs) (by simp)
  termination_by sizeOf xs
end

instance : DecidableEq Expr := Expr.decEq

def commaJoin (xs : List (List String)) : List String := List.intercalate [","] xs

def syntaxDepthLimit : Nat := 16

def Expr.tokensAux : Nat → Expr → List String
  | 0, _ => ["<depth-exceeded>"]
  | fuel + 1, e => match e with
  | .name s | .number s | .string s => [s]
  | .nil => ["nil"]
  | .boolean b => [if b then "true" else "false"]
  | .table xs => ["{"] ++ commaJoin (xs.map (Expr.tokensAux fuel)) ++ ["}"]
  | .field e k => e.tokensAux fuel ++ [".", k]
  | .paren e => ["("] ++ e.tokensAux fuel ++ [")"]
  | .neg e => ["-"] ++ e.tokensAux fuel
  | .logicalNot e => ["not"] ++ e.tokensAux fuel
  | .binary op a b => a.tokensAux fuel ++ [op.token] ++ b.tokensAux fuel
  | .call f xs => f.tokensAux fuel ++ ["("] ++
      commaJoin (xs.map (Expr.tokensAux fuel)) ++ [")"]
  | .method e m xs => e.tokensAux fuel ++ [":", m.token, "("] ++
      commaJoin (xs.map (Expr.tokensAux fuel)) ++ [")"]

def Expr.tokens (e : Expr) : List String := e.tokensAux syntaxDepthLimit

def Expr.precedence : Expr → Nat
  | .binary op _ _ => op.precedence
  | .neg _ | .logicalNot _ => 6
  | .field .. | .call .. | .method .. | .name .. | .paren .. => 8
  | _ => 9

def Expr.isPrefix : Expr → Bool
  | .name .. | .paren .. | .field .. | .call .. | .method .. => true
  | _ => false

/-- These are the only callable expressions in the supported source subset. -/
def supportedCall (f : Expr) (arity : Nat) : Bool :=
  match f, arity with
  | .name "opfunc", 1 => true
  | .name "assert", _ => true
  | .field (.name "math") "sqrt", 1 => true
  | .field (.name "torch") "Tensor", 0 => true
  | .field (.name "x") "new", 1 => true
  | _, _ => false

def Method.arity (m : Method) (n : Nat) : Bool :=
  match m with
  | .size | .zero | .sqrt => n == 0
  | .mul | .cmul | .copy | .typeAs | .resizeAs => n == 1
  | .add => n == 1 || n == 2
  | .addcmul | .addcdiv => n == 3

/-- Precedence constraints select the usual Lua parse, not an arbitrary
parenthesization of the same tokens. Power is right associative; negation has
lower precedence than power, and a power's right operand may be negated. -/
def Expr.validAux : Nat → Nat → Expr → Bool
  | 0, _, _ => false
  | fuel + 1, minimum, e => decide (minimum ≤ e.precedence) && match e with
  | .name s => identifier s
  | .number s => (decimal s).isSome
  | .string s => (decodeAsciiString s).isSome
  | .nil | .boolean _ => true
  | .table xs => xs.all (fun e => e.validAux fuel 1)
  | .field e k => e.isPrefix && e.validAux fuel 8 && identifier k
  | .paren e => e.validAux fuel 1
  | .neg e | .logicalNot e => e.validAux fuel 6
  | .binary op a b =>
      if op == .pow then a.validAux fuel 8 && b.validAux fuel 6
      else a.validAux fuel op.precedence && b.validAux fuel (op.precedence + 1)
  | .call f xs => f.isPrefix && f.validAux fuel 8 && supportedCall f xs.length &&
      xs.all (fun e => e.validAux fuel 1)
  | .method e m xs => e.isPrefix && e.validAux fuel 8 && m.arity xs.length &&
      xs.all (fun e => e.validAux fuel 1)

def Expr.valid (e : Expr) (minimum : Nat := 1) : Bool :=
  e.validAux syntaxDepthLimit minimum

inductive Stmt where
  | localBind (names : List String) (values : List Expr)
  | assignLocal (name : String) (value : Expr)
  | assignField (base : Expr) (key : String) (value : Expr)
  | invoke (call : Expr)
  | branch (condition : Expr) (body : List Stmt)
  | branchElse (condition : Expr) (body alternative : List Stmt)
  | branchElseIf (condition : Expr) (body : List Stmt) (alternative : Stmt)
  | ret (values : List Expr)
  deriving Repr

/- Register executable support for the existing generated SizeOf definitions.
The logical sizeOf bound in Function.valid is unchanged. Same-module inductive
dependencies must be compiled explicitly, in dependency order. -/
compile_inductive% BinOp
compile_inductive% Method
compile_inductive% Expr
compile_inductive% Stmt

mutual
  def Stmt.decEq (a b : Stmt) : Decidable (a = b) := by
    cases a <;> cases b <;> try (solve | apply isFalse; intro h; cases h)
    case localBind.localBind ns vs ms ws =>
      exact decidable_of_iff (ns = ms ∧ vs = ws) (by simp)
    case assignLocal.assignLocal n v m w =>
      exact decidable_of_iff (n = m ∧ v = w) (by simp)
    case assignField.assignField a k v b l w =>
      exact decidable_of_iff (a = b ∧ k = l ∧ v = w) (by simp)
    case invoke.invoke a b => exact decidable_of_iff (a = b) (by simp)
    case branch.branch c xs d ys =>
      letI := Stmt.listDecEq xs ys
      exact decidable_of_iff (c = d ∧ xs = ys) (by simp)
    case branchElse.branchElse c xs zs d ys ws =>
      letI := Stmt.listDecEq xs ys
      letI := Stmt.listDecEq zs ws
      exact decidable_of_iff (c = d ∧ xs = ys ∧ zs = ws) (by simp)
    case branchElseIf.branchElseIf c xs z d ys w =>
      letI := Stmt.listDecEq xs ys
      letI := Stmt.decEq z w
      exact decidable_of_iff (c = d ∧ xs = ys ∧ z = w) (by simp)
    case ret.ret a b => exact decidable_of_iff (a = b) (by simp)
  termination_by sizeOf a

  def Stmt.listDecEq (xs ys : List Stmt) : Decidable (xs = ys) := by
    cases xs with
    | nil => cases ys with
      | nil => exact isTrue rfl
      | cons b bs => exact isFalse (by intro h; cases h)
    | cons a as => cases ys with
      | nil => exact isFalse (by intro h; cases h)
      | cons b bs =>
        letI := Stmt.decEq a b
        letI := Stmt.listDecEq as bs
        exact decidable_of_iff (a = b ∧ as = bs) (by simp)
  termination_by sizeOf xs
end

instance : DecidableEq Stmt := Stmt.decEq

def Stmt.isConditional : Stmt → Bool
  | .branch .. | .branchElse .. | .branchElseIf .. => true
  | _ => false

def Stmt.tokensAux : Nat → Stmt → List String
  | 0, _ => ["<depth-exceeded>"]
  | fuel + 1, s => match s with
  | .localBind ns vs => ["local"] ++ commaJoin (ns.map (fun n => [n])) ++ ["="] ++
      commaJoin (vs.map Expr.tokens)
  | .assignLocal name value => [name, "="] ++ value.tokens
  | .assignField e k v => e.tokens ++ [".", k, "="] ++ v.tokens
  | .invoke e => e.tokens
  | .branch c body => ["if"] ++ c.tokens ++ ["then"] ++
      body.flatMap (Stmt.tokensAux fuel) ++ ["end"]
  | .branchElse c body alternative => ["if"] ++ c.tokens ++ ["then"] ++
      body.flatMap (Stmt.tokensAux fuel) ++ ["else"] ++
      alternative.flatMap (Stmt.tokensAux fuel) ++ ["end"]
  | .branchElseIf c body alternative => ["if"] ++ c.tokens ++ ["then"] ++
      body.flatMap (Stmt.tokensAux fuel) ++ ["elseif"] ++
      (alternative.tokensAux fuel).drop 1
  | .ret vs => ["return"] ++ commaJoin (vs.map Expr.tokens)

def Stmt.tokens (s : Stmt) : List String := s.tokensAux syntaxDepthLimit

def Stmt.validAux : Nat → Stmt → Bool
  | 0, _ => false
  | fuel + 1, s => match s with
  | .localBind ns vs => !ns.isEmpty && ns.all identifier && !vs.isEmpty &&
      vs.all (fun e => e.valid 1)
  | .assignLocal name value => identifier name && value.valid 1
  | .assignField e k v => e.isPrefix && e.valid 8 && identifier k && v.valid 1 &&
      e.tokens.head? != some "("
  | .invoke e => (match e with | .call .. | .method .. => true | _ => false) &&
      e.valid 1 && e.tokens.head? != some "("
  | .branch c body => c.valid 1 && body.all (Stmt.validAux fuel) &&
      ((body.dropLast).all (fun s => match s with | .ret _ => false | _ => true))
  | .branchElse c body alternative =>
      c.valid 1 && body.all (Stmt.validAux fuel) &&
      ((body.dropLast).all (fun s => match s with | .ret _ => false | _ => true)) &&
      alternative.all (Stmt.validAux fuel) &&
      ((alternative.dropLast).all (fun s => match s with | .ret _ => false | _ => true))
  | .branchElseIf c body alternative =>
      c.valid 1 && body.all (Stmt.validAux fuel) &&
      ((body.dropLast).all (fun s => match s with | .ret _ => false | _ => true)) &&
      alternative.isConditional && alternative.validAux fuel
  | .ret vs => vs.all (fun e => e.valid 1)

def Stmt.valid (s : Stmt) : Bool := s.validAux syntaxDepthLimit

structure Function where
  path : List String
  params : List String
  body : List Stmt
  deriving DecidableEq, Repr

def Function.tokens (f : Function) : List String :=
  ["function"] ++ List.intercalate ["."] (f.path.map (fun n => [n])) ++ ["("] ++
    commaJoin (f.params.map (fun n => [n])) ++ [")"] ++ f.body.flatMap Stmt.tokens ++ ["end"]

mutual
  /-- This subset assigns existing parameters/locals only. An assignment to an
  undeclared global or upvalue is rejected at source checking, not ignored. -/
  def localTargetValid : Nat → List String → Stmt → Bool
    | 0, _, _ => false
    | fuel + 1, names, statement => match statement with
      | .assignLocal name _ => names.contains name
      | .branch _ body => localTargetsValid fuel names body
      | .branchElse _ body alternative =>
          localTargetsValid fuel names body && localTargetsValid fuel names alternative
      | .branchElseIf _ body alternative =>
          localTargetsValid fuel names body && localTargetValid fuel names alternative
      | _ => true

  def localTargetsValid : Nat → List String → List Stmt → Bool
    | 0, _, _ => false
    | _ + 1, _, [] => true
    | fuel + 1, names, statement :: rest =>
        localTargetValid fuel names statement &&
          localTargetsValid fuel
            (match statement with | .localBind ns _ => ns ++ names | _ => names) rest
end

def Function.valid (f : Function) : Bool :=
  !f.path.isEmpty && f.path.all identifier && f.params.all identifier &&
    f.body.all Stmt.valid &&
    ((f.body.dropLast).all (fun s => match s with | .ret _ => false | _ => true)) &&
    localTargetsValid (sizeOf f.body + 1) f.params f.body

/-! ## Source-driven recursive-descent parser

The parser has no certificate argument. Expression parsing uses precedence
climbing, with right-associative power above unary negation. The final validity
check restricts calls and depth; it does not select a proposed syntax tree.
-/

structure Cursor where
  remaining : List Lexeme
  previousLine : Nat := 1
  deriving Repr

def Cursor.peek (s : Cursor) : String :=
  match s.remaining with | [] => "<eof>" | t :: _ => t.text

def Cursor.advance (s : Cursor) : Cursor :=
  match s.remaining with
  | [] => s
  | t :: ts => ⟨ts, t.line⟩

def Cursor.expect (s : Cursor) (token : String) : Option Cursor :=
  if s.peek == token then some s.advance else none

def Cursor.name (s : Cursor) : Option (String × Cursor) :=
  if identifier s.peek then some (s.peek, s.advance) else none

/-- Chosen stored-token same-line restriction for call parentheses. It agrees
with ordinary calls in LuaJIT's non-5.2 mode, but is not an exact description of
its lookahead-dependent line counters. Potential crossline table-entry calls
are a conservative exclusion requiring further comparison. Function parameters
and grouping parentheses do not use this operation. -/
def Cursor.callOpen (s : Cursor) : Option Cursor :=
  match s.remaining with
  | t :: _ => if t.text == "(" && t.line == s.previousLine then some s.advance else none
  | [] => none

def binaryToken : String → Option BinOp
  | "or" => some .orElse | "and" => some .andThen | "==" => some .eq | "~=" => some .ne
  | ">" => some .gt | "+" => some .add | "-" => some .sub
  | "*" => some .mul | "/" => some .div | "^" => some .pow
  | _ => none

def methodToken : String → Option Method
  | "size" => some .size | "zero" => some .zero | "mul" => some .mul | "cmul" => some .cmul
  | "add" => some .add | "addcmul" => some .addcmul | "addcdiv" => some .addcdiv
  | "copy" => some .copy | "sqrt" => some .sqrt | "typeAs" => some .typeAs
  | "resizeAs" => some .resizeAs | _ => none

mutual
  def parseExpr : Nat → Nat → Cursor → Option (Expr × Cursor)
    | 0, _, _ => none
    | fuel + 1, minimum, s => do
        let (lhs, s) ← parseAtom fuel s
        parseBinary fuel minimum lhs s

  def parseBinary : Nat → Nat → Expr → Cursor → Option (Expr × Cursor)
    | 0, _, _, _ => none
    | fuel + 1, minimum, lhs, s =>
        match binaryToken s.peek with
        | none => some (lhs, s)
        | some op =>
          if op.precedence < minimum then some (lhs, s) else do
            let (rhs, s) ← parseExpr fuel
              (if op == .pow then op.precedence else op.precedence + 1) s.advance
            parseBinary fuel minimum (.binary op lhs rhs) s

  def parseAtom : Nat → Cursor → Option (Expr × Cursor)
    | 0, _ => none
    | fuel + 1, s => do
        match s.peek with
        | "-" =>
          let (e, s) ← parseExpr fuel 6 s.advance
          pure (.neg e, s)
        | "not" =>
          let (e, s) ← parseExpr fuel 6 s.advance
          pure (.logicalNot e, s)
        | "(" =>
          let (e, s) ← parseExpr fuel 1 s.advance
          let s ← s.expect ")"
          parseSuffix fuel (.paren e) s
        | "{" =>
          let (es, s) ← parseDelimited fuel "}" s.advance
          pure (.table es, s)
        | "nil" => pure (.nil, s.advance)
        | "true" => pure (.boolean true, s.advance)
        | "false" => pure (.boolean false, s.advance)
        | token =>
          if identifier token then parseSuffix fuel (.name token) s.advance
          else if (decimal token).isSome then pure (.number token, s.advance)
          else if (decodeAsciiString token).isSome then pure (.string token, s.advance)
          else none

  def parseSuffix : Nat → Expr → Cursor → Option (Expr × Cursor)
    | 0, _, _ => none
    | fuel + 1, e, s => do
        match s.peek with
        | "." =>
          let (key, s) ← s.advance.name
          parseSuffix fuel (.field e key) s
        | ":" =>
          let m ← methodToken s.advance.peek
          let s ← s.advance.advance.callOpen
          let (args, s) ← parseDelimited fuel ")" s
          if m.arity args.length then parseSuffix fuel (.method e m args) s else none
        | "(" =>
          let s ← s.callOpen
          let (args, s) ← parseDelimited fuel ")" s
          if supportedCall e args.length then parseSuffix fuel (.call e args) s else none
        | _ => pure (e, s)

  def parseValues : Nat → Cursor → Option (List Expr × Cursor)
    | 0, _ => none
    | fuel + 1, s => do
        let (e, s) ← parseExpr fuel 1 s
        if s.peek == "," then
          let (es, s) ← parseValues fuel s.advance
          pure (e :: es, s)
        else pure ([e], s)

  def parseDelimited : Nat → String → Cursor → Option (List Expr × Cursor)
    | 0, _, _ => none
    | fuel + 1, closing, s => do
        if s.peek == closing then pure ([], s.advance) else
          let (es, s) ← parseValues fuel s
          let s ← s.expect closing
          pure (es, s)
end

def parseNames : Nat → String → Cursor → Option (List String × Cursor)
  | 0, _, _ => none
  | fuel + 1, separator, s => do
      let (name, s) ← s.name
      if s.peek == separator then
        let (names, s) ← parseNames fuel separator s.advance
        pure (name :: names, s)
      else pure ([name], s)

mutual
  def parseBlock : Nat → Cursor → Option (List Stmt × Cursor)
    | 0, _ => none
    | fuel + 1, s => do
        if ["end", "else", "elseif"].contains s.peek then pure ([], s) else
          let (statement, s) ← parseStatement fuel s
          if let .ret _ := statement then
            if ["end", "else", "elseif"].contains s.peek then pure ([statement], s) else none
          else
            let (rest, s) ← parseBlock fuel s
            pure (statement :: rest, s)

  def parseStatement : Nat → Cursor → Option (Stmt × Cursor)
    | 0, _ => none
    | fuel + 1, s => do
        match s.peek with
        | "local" =>
          let (names, s) ← parseNames fuel "," s.advance
          let s ← s.expect "="
          let (values, s) ← parseValues fuel s
          pure (.localBind names values, s)
        | "if" =>
          let (condition, s) ← parseExpr fuel 1 s.advance
          let s ← s.expect "then"
          let (body, s) ← parseBlock fuel s
          parseIfTail fuel condition body s
        | "return" =>
          if ["end", "else", "elseif"].contains s.advance.peek then
            pure (.ret [], s.advance) else
            let (values, s) ← parseValues fuel s.advance
            pure (.ret values, s)
        | _ =>
          -- Parenthesis-leading statements remain outside the supported subset.
          if s.peek == "(" then none else
            let (e, s) ← parseExpr fuel 1 s
            if s.peek == "=" then
              match e with
              | .field base key =>
                let (value, s) ← parseExpr fuel 1 s.advance
                pure (.assignField base key value, s)
              | .name name =>
                let (value, s) ← parseExpr fuel 1 s.advance
                pure (.assignLocal name value, s)
              | _ => none
            else match e with
              | .call .. | .method .. => pure (.invoke e, s)
              | _ => none

  /-- The initial condition and block have already been read. An elseif is
  parsed here only, never as a free-standing statement. Exactly one end closes
  the complete conditional chain. -/
  def parseIfTail : Nat → Expr → List Stmt → Cursor → Option (Stmt × Cursor)
    | 0, _, _, _ => none
    | fuel + 1, condition, body, s => do
        match s.peek with
        | "end" => pure (.branch condition body, s.advance)
        | "else" =>
            let (alternative, s) ← parseBlock fuel s.advance
            let s ← s.expect "end"
            pure (.branchElse condition body alternative, s)
        | "elseif" =>
            let (nextCondition, s) ← parseExpr fuel 1 s.advance
            let s ← s.expect "then"
            let (nextBody, s) ← parseBlock fuel s
            let (alternative, s) ← parseIfTail fuel nextCondition nextBody s
            pure (.branchElseIf condition body alternative, s)
        | _ => none
end

/-- Parse one complete function, with no unchecked leading or trailing code.
Fuel depends only on source-token count, never on a proposed certificate. -/
def parseFunction (ts : List Lexeme) : Option Function := do
  let fuel := 4 * ts.length + 32
  let s ← (Cursor.mk ts 1).expect "function"
  let (path, s) ← parseNames fuel "." s
  let s ← s.expect "("
  let (params, s) ← if s.peek == ")" then some ([], s.advance) else do
    let (params, s) ← parseNames fuel "," s
    let s ← s.expect ")"
    pure (params, s)
  let (body, s) ← parseBlock fuel s
  let s ← s.expect "end"
  if !s.remaining.isEmpty then none else
    let f : Function := ⟨path, params, body⟩
    if f.valid then some f else none

def parseSource (source : String) : Option Function :=
  (tokenizeLocated source).bind parseFunction

/-- A source-driven parse together with the separately checked tree restrictions
and full token coverage. This is not a theorem about the LuaJIT C parser. -/
structure SourceGrammar (source : String) (f : Function) : Prop where
  wellFormed : f.valid = true
  allTokens : tokenize source = some f.tokens
  parsed : parseSource source = some f

def checkSource (source : String) (f : Function) : Bool :=
  f.valid && tokenize source == some f.tokens && decide (parseSource source = some f)

theorem checkSource_sound {source : String} {f : Function}
    (h : checkSource source f = true) : SourceGrammar source f := by
  simp only [checkSource, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem checkSource_complete {source : String} {f : Function}
    (h : SourceGrammar source f) : checkSource source f = true := by
  simp [checkSource, h.wellFormed, h.allTokens, h.parsed]

theorem checkSource_parses {source : String} {f : Function}
    (h : checkSource source f = true) : parseSource source = some f :=
  (checkSource_sound h).parsed

/-- Certificate choice cannot change a successfully checked syntax tree. -/
theorem accepted_certificate_unique {source : String} {f g : Function}
    (hf : checkSource source f = true) (hg : checkSource source g = true) : f = g := by
  exact Option.some.inj ((checkSource_parses hf).symm.trans (checkSource_parses hg))

theorem SourceGrammar.unique {source : String} {f g : Function}
    (hf : SourceGrammar source f) (hg : SourceGrammar source g) : f = g := by
  exact Option.some.inj (hf.parsed.symm.trans hg.parsed)

theorem callOpen_same_line {s t : Cursor} (h : s.callOpen = some t) :
    ∃ first rest, s.remaining = first :: rest ∧ first.text = "(" ∧
      first.line = s.previousLine ∧ t = s.advance := by
  cases hs : s.remaining with
  | nil => simp [Cursor.callOpen, hs] at h
  | cons first rest =>
    simp only [Cursor.callOpen, hs] at h
    split at h
    next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      exact ⟨first, rest, rfl, hc.1, hc.2, (Option.some.inj h).symm⟩
    next => contradiction

theorem callOpen_reject_crossline (first : Lexeme) (rest : List Lexeme) (previous : Nat)
    (h : first.line ≠ previous) : (Cursor.mk (first :: rest) previous).callOpen = none := by
  simp [Cursor.callOpen, h]

theorem located_crlf (fuel line : Nat) (rest : List Char) :
    lexLocatedAux (fuel + 1) line ('\r' :: '\n' :: rest) =
      lexLocatedAux fuel (line + 1) rest := rfl

theorem located_lfcr (fuel line : Nat) (rest : List Char) :
    lexLocatedAux (fuel + 1) line ('\n' :: '\r' :: rest) =
      lexLocatedAux fuel (line + 1) rest := rfl

theorem long_comment_first_close (line : Nat) (rest : List Char) :
    skipLocatedComment line (']' :: ']' :: rest) = some (line, rest) := rfl

/-- Inner openers do not start nested comments in the selected LuaJIT dialect. -/
theorem long_comment_inner_open (line : Nat) (rest : List Char) :
    skipLocatedComment line ('[' :: '[' :: rest) = skipLocatedComment line rest := rfl

end AdamW.Lua
