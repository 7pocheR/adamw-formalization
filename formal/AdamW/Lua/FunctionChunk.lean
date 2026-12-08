import AdamW.Lua.CallbackSemantics

/-! A complete single-function chunk with explicit leading empty statements.
The dialect parameter records syntax eligibility, not a historical build fact.
Invocation remains invocation of an already resolved function, not installation. -/

namespace AdamW.Lua

variable {n : Nat}

inductive LuaDialect where
  | luaJIT51 | luaJIT52
  deriving DecidableEq, Repr

structure FunctionChunk where
  leadingSemicolons : Nat
  function : Function
  deriving DecidableEq, Repr

def FunctionChunk.tokens (chunk : FunctionChunk) : List String :=
  List.replicate chunk.leadingSemicolons ";" ++ chunk.function.tokens

/-- Leading semicolons are consumed and counted, not dropped from a certificate.
Internal/trailing semicolons are outside this finite subset. -/
def parseChunk (dialect : LuaDialect) (tokens : List Lexeme) : Option FunctionChunk := do
  let leading := tokens.takeWhile (fun t => t.text == ";")
  if dialect == .luaJIT51 && !leading.isEmpty then none
  else if dialect == .luaJIT52 && tokens.any (fun t => t.text == "goto") then none else
    let f ← parseFunction (tokens.drop leading.length)
    pure ⟨leading.length, f⟩

def parseChunkSource (dialect : LuaDialect) (source : String) : Option FunctionChunk :=
  (tokenizeLocated source).bind (parseChunk dialect)

structure ChunkGrammar (dialect : LuaDialect) (source : String)
    (chunk : FunctionChunk) : Prop where
  wellFormed : chunk.function.valid = true
  allTokens : tokenize source = some chunk.tokens
  parsed : parseChunkSource dialect source = some chunk

def checkChunk (dialect : LuaDialect) (source : String) (chunk : FunctionChunk) : Bool :=
  chunk.function.valid && tokenize source == some chunk.tokens &&
    decide (parseChunkSource dialect source = some chunk)

theorem checkChunk_sound {dialect source chunk}
    (h : checkChunk dialect source chunk = true) : ChunkGrammar dialect source chunk := by
  simp only [checkChunk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

theorem checkChunk_complete {dialect source chunk}
    (h : ChunkGrammar dialect source chunk) : checkChunk dialect source chunk = true := by
  simp [checkChunk, h.wellFormed, h.allTokens, h.parsed]

theorem checkChunk_of_components {dialect : LuaDialect} {source : String}
    {chunk : FunctionChunk} {tokens : List Lexeme}
    (hv : chunk.function.valid = true)
    (hl : tokenizeLocated source = some tokens)
    (ht : tokens.map Lexeme.text = chunk.tokens)
    (hp : parseChunk dialect tokens = some chunk) :
    checkChunk dialect source chunk = true := by
  apply checkChunk_complete
  refine ⟨hv, ?_, ?_⟩
  · simp [tokenize, hl, ht]
  · simp [parseChunkSource, hl, hp]

theorem accepted_chunk_unique {dialect source a b}
    (ha : checkChunk dialect source a = true)
    (hb : checkChunk dialect source b = true) : a = b :=
  Option.some.inj ((checkChunk_sound ha).parsed.symm.trans (checkChunk_sound hb).parsed)

noncomputable section

/-- Interpret the function body extracted from the complete chunk. Leading
empty statements have no store effect; top-level function installation is not
implemented by this entry point. -/
def interpretChunk (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (dialect : LuaDialect) (source : String) (s : Store n) : Option (Flow × Store n) :=
  (parseChunkSource dialect source).bind (fun chunk => exec cb fuel chunk.function.body s)

def interpretChunkWithCallback (cb : StoreCallback n) (fuel : Nat)
    (dialect : LuaDialect) (source : String) (s : Store n) : Option (Flow × Store n) :=
  (parseChunkSource dialect source).bind
    (fun chunk => execWithCallback cb fuel chunk.function.body s)

def invokeParsedChunk (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (dialect : LuaDialect)
    (source : String) (args : List Value) (caller : Store n) :
    Option (List Value × Store n) :=
  (parseChunkSource dialect source).bind
    (fun chunk => invokeResolved cb fuel environment chunk.function args caller)

def invokeParsedChunkWithCallback (cb : StoreCallback n) (fuel : Nat)
    (environment : InvocationEnvironment) (dialect : LuaDialect)
    (source : String) (args : List Value) (caller : Store n) :
    Option (List Value × Store n) :=
  (parseChunkSource dialect source).bind
    (fun chunk => invokeResolvedWithCallback cb fuel environment chunk.function args caller)

theorem invokeParsedChunk_of_accepted (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (dialect : LuaDialect) (source : String)
    (chunk : FunctionChunk) (args : List Value) (caller : Store n)
    (h : checkChunk dialect source chunk = true) :
    invokeParsedChunk cb fuel environment dialect source args caller =
      invokeResolved cb fuel environment chunk.function args caller := by
  simp [invokeParsedChunk, (checkChunk_sound h).parsed]

theorem invokeParsedChunkWithCallback_of_accepted (cb : StoreCallback n) (fuel : Nat)
    (environment : InvocationEnvironment) (dialect : LuaDialect) (source : String)
    (chunk : FunctionChunk) (args : List Value) (caller : Store n)
    (h : checkChunk dialect source chunk = true) :
    invokeParsedChunkWithCallback cb fuel environment dialect source args caller =
      invokeResolvedWithCallback cb fuel environment chunk.function args caller := by
  simp [invokeParsedChunkWithCallback, (checkChunk_sound h).parsed]

theorem invokeParsedChunk_fresh (cb : Vec n → ℝ × Vec n) (fuel : Nat)
    (environment : InvocationEnvironment) (dialect : LuaDialect) (source : String)
    (args : List Value) (caller : Store n) :
    invokeParsedChunkWithCallback (freshCallback cb) fuel environment dialect source args caller =
      invokeParsedChunk cb fuel environment dialect source args caller := by
  simp only [invokeParsedChunkWithCallback, invokeParsedChunk, invokeResolvedWithCallback_fresh]

end

end AdamW.Lua
