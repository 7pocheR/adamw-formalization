import Lean

/-! Kernel-checked access to string literals as explicit character lists.

The term elaborators below build, from a definition whose value is a string literal (or a list
literal of string literals), the character list that the kernel itself produces for a string
literal: cells `@List.cons.{0} Char (Char.ofNat n)` ending in `@List.nil.{0} Char` (the kernel's
`string_lit_to_constructor`; the elaborator mirror is `Lean.Expr.toCtorIfLit`). Cells are bound by
`let` in blocks of 64, so kernel type inference checks one block at a time.

These elaborators and tactics only construct terms; the characters they read from a literal are
not trusted. The tactics assign a proof term without elaborator-side checking, so the kernel
performs the only check: it compares each expansion with its own expansion of the literal. The
lemmas at the end are ordinary kernel-checked theorems about all character lists. -/

namespace AdamW.Lua.SourceLiteralExpansion

section LiteralExpansion
open Lean Elab Term Tactic Meta

/-- The expansion of a string literal into cells `@List.cons.{0} Char (Char.ofNat n)` ending in
`@List.nil.{0} Char`. The cells are bound by `let` in chunks of 64; zeta-reduction gives exactly the
flat expansion. -/
private def literalCharsExpr (s : String) : Expr := Id.run do
  let charTy : Expr := Lean.mkConst ``Char
  let listTy := mkApp (Lean.mkConst ``List [Lean.Level.zero]) charTy
  let cs := s.toList.toArray
  let size := 64
  let count := (cs.size + size - 1) / size
  if count == 0 then
    return mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) charTy
  let mut values : Array Expr := #[]
  for j in [0:count] do
    let hi := cs.size - j * size
    let lo := hi - min size hi
    let mut v := if j == 0 then mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) charTy else mkBVar 0
    for k in [0:hi - lo] do
      let c := cs[hi - 1 - k]!
      v := mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) charTy (mkApp (Lean.mkConst ``Char.ofNat) (mkRawNatLit c.toNat)) v
    values := values.push v
  let mut body := mkBVar 0
  for j' in [0:count] do
    let j := count - 1 - j'
    body := mkLet (Name.mkSimple s!"literalCells{j}") listTy values[j]! body
  return body

/-- The string literals, in order, of a list literal, through the `let` intermediates that long
list literals elaborate to (Init/NotationExtra.lean, `%[...]`). Nothing is evaluated; any other
form is an error. `fuel` only bounds the walk. -/
private def stringLiteralsOf : Nat → Expr → Array String → MetaM (Array String)
  | 0, _, _ => throwError "source_chunk_chars%: list literal is too long"
  | fuel + 1, e, acc =>
    match e with
    | .mdata _ b => stringLiteralsOf fuel b acc
    | .letE _ _ v b _ => stringLiteralsOf fuel (b.instantiate1 v) acc
    | _ =>
      if e.isAppOfArity ``List.nil 1 then
        pure acc
      else if e.isAppOfArity ``List.cons 3 then
        match e.appFn!.appArg!.consumeMData with
        | .lit (.strVal s) => stringLiteralsOf fuel e.appArg! (acc.push s)
        | h => throwError "source_chunk_chars%: list element is not a string literal{indentExpr h}"
      else
        throwError "source_chunk_chars%: not a list literal{indentExpr e}"

/-- `source_literal_chars% c` is the expansion above of the string literal that is the value of
definition `c`. -/
elab "source_literal_chars% " c:ident : term => do
  let name ← resolveGlobalConstNoOverload c
  match (← getConstInfo name).value? with
  | some (.lit (.strVal s)) => return literalCharsExpr s
  | _ => throwError "source_literal_chars%: {name} is not defined as a string literal"

/-- `source_chunk_chars% c` is the list of expansions of the string literals, in order, in the
list-literal value of definition `c`. -/
elab "source_chunk_chars% " c:ident : term => do
  let name ← resolveGlobalConstNoOverload c
  let some value := (← getConstInfo name).value?
    | throwError "source_chunk_chars%: {name} has no definition value"
  let parts ← stringLiteralsOf 1000000 value #[]
  let charListTy := mkApp (Lean.mkConst ``List [Lean.Level.zero]) (Lean.mkConst ``Char)
  let mut result := mkApp (Lean.mkConst ``List.nil [Lean.Level.zero]) charListTy
  for s in parts.reverse do
    result := mkApp3 (Lean.mkConst ``List.cons [Lean.Level.zero]) charListTy (literalCharsExpr s) result
  return result

/-- Closes `s.toList = l` with the core theorem `String.toList_ofList (l := l)`. The elaborator
unfolds nothing; the kernel checks that `String.ofList l` is `s`, which holds when `l` is the
literal's own expansion. -/
elab "source_literal_toList" : tactic => do
  let goal ← getMainGoal
  let some (_, _, rhs) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "source_literal_toList: the goal is not an equality"
  goal.assign (mkApp (Lean.mkConst ``String.toList_ofList) rhs)
  replaceMainGoal []

/-- Closes `a = b` with `Eq.refl a`. The elaborator checks nothing; the kernel checks that `a` and
`b` are definitionally equal. -/
elab "source_kernel_refl" : tactic => do
  let goal ← getMainGoal
  let some (_, lhs, _) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "source_kernel_refl: the goal is not an equality"
  goal.assign (← Lean.Meta.mkEqRefl lhs)
  replaceMainGoal []

end LiteralExpansion

/-- Character lists are equal when the core comparison `List.beq` returns `true`. -/
theorem charList_eq_of_beq : ∀ {l₁ l₂ : List Char}, List.beq l₁ l₂ = true → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: as, b :: bs, h => by
      rw [List.beq_cons_cons, Bool.and_eq_true] at h
      rw [beq_iff_eq.mp h.1, charList_eq_of_beq h.2]

/-- `List.beq` returns `true` on equal character lists. -/
theorem charList_beq_self : ∀ l : List Char, List.beq l l = true
  | [] => rfl
  | a :: as => by
      simp only [List.beq_cons_cons, beq_self_eq_true, charList_beq_self as, Bool.and_self]

/-- Character lists differ when `List.beq` returns `false`. -/
theorem charList_ne_of_beq_false {l₁ l₂ : List Char} (h : List.beq l₁ l₂ = false) :
    l₁ ≠ l₂ := by
  intro heq
  rw [heq, charList_beq_self] at h
  simp at h

/-- Decoding the `String.ofList` image of each part gives the concatenated parts. -/
theorem flatMap_toList_map_ofList (parts : List (List Char)) :
    (List.map String.ofList parts).flatMap String.toList = parts.flatten := by
  induction parts with
  | nil => rfl
  | cons part rest ih =>
      simp only [List.map_cons, List.flatMap_cons, String.toList_ofList, ih, List.flatten_cons]

end AdamW.Lua.SourceLiteralExpansion
