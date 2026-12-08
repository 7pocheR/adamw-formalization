import AdamW.Lua.AdamInvocation

noncomputable section
namespace AdamW.Lua

variable {n : Nat}

theorem lookup_bindLocal_other (s : Store n) (name key : String) (v : Value)
    (h : name ≠ key) :
    lookupLocal (bindLocal s name v).locals key = lookupLocal s.locals key := by
  cases hs : s.locals <;> simp [bindLocal, hs, lookupLocal, lookupFrame, h]

structure DefaultBinding where
  name : String
  key : String
  literal : String
  rational : ℚ

def DefaultBinding.statement (b : DefaultBinding) : Stmt :=
  .localBind [b.name] [.binary .orElse (.field (.name "config") b.key) (.number b.literal)]

def DefaultBinding.value (b : DefaultBinding) (field : String → Value) : Value :=
  let v := field b.key
  if v.truthy then v else .number (b.rational : ℝ)

/-- Sequential execution of actual default-binding statements. The hypotheses
only validate literals, local names, and the input table reference. -/
theorem exec_default_bindings (callback : Vec n → ℝ × Vec n) (fuel : Nat)
    (bs : List DefaultBinding) (s : Store n) (ref : Nat)
    (hl : lookupLocal s.locals "config" = .tableRef ref) (hr : ref < s.nextTable)
    (hd : ∀ b ∈ bs, decimal b.literal = some b.rational)
    (hn : ∀ b ∈ bs, b.name ≠ "config") :
    exec callback (fuel + bs.length + 7) (bs.map DefaultBinding.statement) s =
      some (.next, bindLocals s (bs.map DefaultBinding.name)
        (bs.map (fun b => b.value (fun key => s.tables ref (.name key))))) := by
  induction bs generalizing s with
  | nil => simp [exec, bindLocals]
  | cons b bs ih =>
      have hb := hd b (by simp)
      have hsel : selectDefault (s.tables ref (.name b.key)) b.literal =
          some (b.value (fun key => s.tables ref (.name key))) := by
        simpa [DefaultBinding.value, defaultedValue] using
          selectDefault_eq_defaultedValue (some (s.tables ref (.name b.key))) b.literal b.rational hb
      have hs := exec_default_binding callback (fuel + bs.length + 1) s
        b.name b.key b.literal ref (s.tables ref (.name b.key))
        (b.value (fun key => s.tables ref (.name key))) hl hr rfl hsel
      simp only [Nat.add_assoc] at hs
      have hi := ih (bindLocal s b.name (b.value (fun key => s.tables ref (.name key))))
        (by rw [lookup_bindLocal_other _ _ _ _ (hn b (by simp))]; exact hl)
        (by simpa [bindLocal] using hr)
        (fun q hq => hd q (by simp [hq])) (fun q hq => hn q (by simp [hq]))
      simpa [List.map_cons, List.length_cons, DefaultBinding.statement, exec,
        hs, bindLocals, firstValue, Nat.add_assoc, bindLocal] using hi

def adamDefaultBindings : List DefaultBinding := [
  ⟨"lr", "learningRate", "0.001", 1 / 1000⟩,
  ⟨"lrd", "learningRateDecay", "0", 0⟩,
  ⟨"beta1", "beta1", "0.9", 9 / 10⟩,
  ⟨"beta2", "beta2", "0.999", 999 / 1000⟩,
  ⟨"epsilon", "epsilon", "1e-8", 1 / 100000000⟩,
  ⟨"wd", "weightDecay", "0", 0⟩]

theorem adamDefaultBindings_source : adamDefaultBindings.map DefaultBinding.statement =
    (AdamSyntax.prologue.drop 2).take 6 := rfl

theorem adamDefaultBindings_literals : ∀ b ∈ adamDefaultBindings,
    decimal b.literal = some b.rational := by
  intro b hb
  simp [adamDefaultBindings] at hb
  rcases hb with h | h | h | h | h | h <;> subst b <;> simp

theorem adamDefaultBindings_names : ∀ b ∈ adamDefaultBindings, b.name ≠ "config" := by
  intro b hb
  simp [adamDefaultBindings] at hb
  rcases hb with h | h | h | h | h | h <;> subst b <;> decide

end AdamW.Lua
