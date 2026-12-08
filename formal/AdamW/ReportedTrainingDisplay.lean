import AdamW.ExecutionReported
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
Finite cover and witness deductions for a single drawn trace. Coordinates are
twice the horizontal pixel coordinate and 10^12 times cross-entropy. A trace is
a set of real points, not a list of invented training measurements. Source
association and the constraints on that set are separate premises.
-/
namespace AdamW.ReportedTrainingDisplay

open AdamW.Execution

structure DisplayMeaning where
  source : PaperLocation
  dataset : String
  method : String
  horizontalDomain : Reading
  metric : String

structure Bound where
  x2 : Int
  lossUnits : Nat
  deriving DecidableEq, Repr

abbrev Blocks := List (List Bound)

def InBlocks (r : Bound) (bs : Blocks) : Prop := ∃ b ∈ bs, r ∈ b

def merge : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (min a b)

def Below (o : Option Int) (x : Int) : Prop := ∃ y, o = some y ∧ y ≤ x

theorem below_merge (a b : Option Int) (x : Int) :
    Below (merge a b) x ↔ Below a x ∨ Below b x := by
  cases a <;> cases b <;> simp [merge, Below, min_le_iff]

def queryRows (accept : Bound → Bool) : List Bound → Option Int
  | [] => none
  | r :: rs => merge (if accept r then some r.x2 else none) (queryRows accept rs)

def queryWith (accept : Bound → Bool) : Blocks → Option Int
  | [] => none
  | b :: bs => merge (queryRows accept b) (queryWith accept bs)

theorem queryRows_below (accept : Bound → Bool) (rs : List Bound) (x : Int) :
    Below (queryRows accept rs) x ↔ ∃ r ∈ rs, accept r = true ∧ r.x2 ≤ x := by
  induction rs with
  | nil => simp [queryRows, Below]
  | cons r rs ih =>
    rw [queryRows, below_merge, ih]
    cases h : accept r <;> simp [h, Below]

theorem queryWith_below (accept : Bound → Bool) (bs : Blocks) (x : Int) :
    Below (queryWith accept bs) x ↔
      ∃ r, InBlocks r bs ∧ accept r = true ∧ r.x2 ≤ x := by
  induction bs with
  | nil => simp [queryWith, Below, InBlocks]
  | cons b bs ih =>
    rw [queryWith, below_merge, queryRows_below, ih]
    simp only [InBlocks, List.mem_cons]
    aesop

/-- Targets here are rational multiples of 10^-12 cross-entropy. Equality is eligible. -/
def query (bs : Blocks) (q : ℚ) : Option Int :=
  queryWith (fun r => decide ((r.lossUnits : ℚ) ≤ q)) bs

/-- Nonnegative source-query domain. -/
abbrev LossTarget := {q : ℚ // 0 ≤ q}

/-- Public cross-entropy target, without integer rounding. -/
def queryLoss (bs : Blocks) (q : LossTarget) : Option Int := query bs (1000000000000 * q.val)

def queryNat (bs : Blocks) (q : Nat) : Option Int :=
  queryWith (fun r => decide (r.lossUnits ≤ q)) bs

theorem queryNat_eq (bs : Blocks) (q : Nat) : queryNat bs q = query bs q := by
  unfold queryNat query
  congr 1
  funext r
  simp

theorem query_below (bs : Blocks) (q : ℚ) (x : Int) :
    Below (query bs q) x ↔
      ∃ r, InBlocks r bs ∧ (r.lossUnits : ℚ) ≤ q ∧ r.x2 ≤ x := by
  simpa [query] using queryWith_below (fun r => decide ((r.lossUnits : ℚ) ≤ q)) bs x

theorem breakpoint_included (bs : Blocks) (r : Bound) (hr : InBlocks r bs) :
    Below (query bs (r.lossUnits : ℚ)) r.x2 :=
  (query_below bs _ _).mpr ⟨r, hr, le_rfl, le_rfl⟩

theorem query_none_iff (bs : Blocks) (q : ℚ) :
    query bs q = none ↔ ¬ ∃ r, InBlocks r bs ∧ (r.lossUnits : ℚ) ≤ q := by
  constructor
  · intro h ⟨r, hr, hq⟩
    have hb := (query_below bs q r.x2).mpr ⟨r, hr, hq, le_rfl⟩
    simpa [h, Below] using hb
  · intro h
    cases he : query bs q with
    | none => rfl
    | some x =>
      obtain ⟨r, hr, hq, _⟩ := (query_below bs q x).mp ⟨x, he, le_rfl⟩
      exact False.elim (h ⟨r, hr, hq⟩)

theorem query_minimum (bs : Blocks) (q : ℚ) (m : Int) (hm : query bs q = some m) :
    (∃ r, InBlocks r bs ∧ (r.lossUnits : ℚ) ≤ q ∧ r.x2 = m) ∧
    (∀ r, InBlocks r bs → (r.lossUnits : ℚ) ≤ q → m ≤ r.x2) := by
  have lower : ∀ r, InBlocks r bs → (r.lossUnits : ℚ) ≤ q → m ≤ r.x2 := by
    intro r hr hq
    have hb := (query_below bs q r.x2).mpr ⟨r, hr, hq, le_rfl⟩
    simpa [Below, hm] using hb
  obtain ⟨r, hr, hq, hx⟩ := (query_below bs q m).mp ⟨m, hm, le_rfl⟩
  exact ⟨⟨r, hr, hq, le_antisymm hx (lower r hr hq)⟩, lower⟩

/-- The block evaluation implements the existing finite minimum semantics. -/
theorem query_agrees_minimum (bs : Blocks) (q : ℚ) (m : Int)
    (hm : query bs q = some m) :
    ExperimentComparisons.minimumValue
      (bs.flatten.toFinset.filter fun r => (r.lossUnits : ℚ) ≤ q)
      (fun r => (r.x2 : ℚ)) = some (m : ℚ) := by
  obtain ⟨⟨r, hr, hq, he⟩, hmin⟩ := query_minimum bs q m hm
  apply (ExperimentComparisons.minimumValue_eq_some_iff _ _ _).mpr
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · simpa [InBlocks] using And.intro hr hq
  · intro s hs
    have hs' : InBlocks s bs ∧ (s.lossUnits : ℚ) ≤ q := by
      simpa [InBlocks] using hs
    have hh := hmin s hs'.1 hs'.2
    change (r.x2 : ℚ) ≤ (s.x2 : ℚ)
    rw [he]
    exact_mod_cast hh
  · exact_mod_cast he

abbrev Trace := Set (ℝ × ℝ)

def Attains (C : Trace) (q : ℚ) : Prop := ∃ p ∈ C, p.2 ≤ (q : ℝ)

def First (C : Trace) (q : ℚ) (x : ℝ) : Prop :=
  (∃ p ∈ C, p.2 ≤ (q : ℝ) ∧ p.1 = x) ∧
  ∀ p ∈ C, p.2 ≤ (q : ℝ) → x ≤ p.1

theorem first_exists (C : Trace) (q : ℚ) (hc : IsCompact C) (ha : Attains C q) :
    ∃ x, First C q x := by
  let S : Trace := C ∩ {p | p.2 ≤ (q : ℝ)}
  have hs : IsCompact S := hc.inter_right (isClosed_le continuous_snd continuous_const)
  have hn : S.Nonempty := by
    obtain ⟨p, hp, hq⟩ := ha
    exact ⟨p, hp, hq⟩
  obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn hn continuous_fst.continuousOn
  refine ⟨p.1, ⟨p, hp.1, hp.2, rfl⟩, ?_⟩
  intro r hr hq
  exact hmin ⟨hr, hq⟩

theorem first_unique (C : Trace) (q : ℚ) (x y : ℝ)
    (hx : First C q x) (hy : First C q y) : x = y := by
  obtain ⟨p, hp, hqp, hpx⟩ := hx.1
  obtain ⟨r, hr, hqr, hry⟩ := hy.1
  have hxy := hx.2 r hr hqr
  have hyx := hy.2 p hp hqp
  rw [hpx] at hyx
  rw [hry] at hxy
  exact le_antisymm hxy hyx

/-- Exact trace query. Compactness is used only to establish the first point. -/
noncomputable def traceQuery (C : Trace) (hc : IsCompact C) (q : ℚ) : Option ℝ := by
  classical
  exact if h : Attains C q then some (Classical.choose (first_exists C q hc h)) else none

theorem traceQuery_none_iff (C : Trace) (hc : IsCompact C) (q : ℚ) :
    traceQuery C hc q = none ↔ ¬ Attains C q := by
  classical
  simp [traceQuery]

theorem traceQuery_some_iff (C : Trace) (hc : IsCompact C) (q : ℚ) (x : ℝ) :
    traceQuery C hc q = some x ↔ First C q x := by
  classical
  by_cases ha : Attains C q
  · have hf := Classical.choose_spec (first_exists C q hc ha)
    simp only [traceQuery, dif_pos ha, Option.some.injEq]
    constructor
    · intro h; simpa [h] using hf
    · intro h; exact first_unique C q _ x hf h
  · simp only [traceQuery, dif_neg ha, reduceCtorEq, false_iff]
    intro hf
    obtain ⟨p, hp, hq, _⟩ := hf.1
    exact ha ⟨p, hp, hq⟩

def Covers (bs : Blocks) (C : Trace) : Prop :=
  ∀ p ∈ C, ∃ r, InBlocks r bs ∧ (r.x2 : ℝ) ≤ p.1 ∧ (r.lossUnits : ℝ) ≤ p.2

def Witnesses (bs : Blocks) (C : Trace) : Prop :=
  ∀ r, InBlocks r bs → ∃ p ∈ C, p.1 ≤ (r.x2 : ℝ) ∧ p.2 ≤ (r.lossUnits : ℝ)

theorem cover_none (bs : Blocks) (C : Trace) (q : ℚ)
    (hc : Covers bs C) (hn : query bs q = none) : ¬ Attains C q := by
  intro ⟨p, hp, hq⟩
  obtain ⟨r, hr, _, hl⟩ := hc p hp
  have hreal : (r.lossUnits : ℝ) ≤ (q : ℝ) := hl.trans hq
  have hrat : (r.lossUnits : ℚ) ≤ q := by exact_mod_cast hreal
  exact (query_none_iff bs q).mp hn ⟨r, hr, hrat⟩

theorem cover_traceQuery_none (bs : Blocks) (C : Trace) (q : ℚ)
    (hc : IsCompact C) (hcover : Covers bs C) (hn : query bs q = none) :
    traceQuery C hc q = none :=
  (traceQuery_none_iff C hc q).mpr (cover_none bs C q hcover hn)

theorem cover_first_lower (bs : Blocks) (C : Trace) (q : ℚ) (m : Int) (x : ℝ)
    (hc : Covers bs C) (hm : query bs q = some m) (hf : First C q x) : (m : ℝ) ≤ x := by
  obtain ⟨p, hp, hq, hx⟩ := hf.1
  obtain ⟨r, hr, hxr, hl⟩ := hc p hp
  have hreal : (r.lossUnits : ℝ) ≤ (q : ℝ) := hl.trans hq
  have hrat : (r.lossUnits : ℚ) ≤ q := by exact_mod_cast hreal
  have hmin := (query_minimum bs q m hm).2 r hr hrat
  have hcast : (m : ℝ) ≤ (r.x2 : ℝ) := by exact_mod_cast hmin
  exact hx ▸ hcast.trans hxr

theorem witness_attains (bs : Blocks) (C : Trace) (q : ℚ) (m : Int)
    (hw : Witnesses bs C) (hm : query bs q = some m) : Attains C q := by
  obtain ⟨r, hr, hq, _⟩ := (query_minimum bs q m hm).1
  obtain ⟨p, hp, _, hl⟩ := hw r hr
  have hcast : (r.lossUnits : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  exact ⟨p, hp, hl.trans hcast⟩

theorem witness_first_upper (bs : Blocks) (C : Trace) (q : ℚ) (m : Int) (x : ℝ)
    (hw : Witnesses bs C) (hm : query bs q = some m) (hf : First C q x) : x ≤ (m : ℝ) := by
  obtain ⟨r, hr, hq, hx⟩ := (query_minimum bs q m hm).1
  obtain ⟨p, hp, hxp, hl⟩ := hw r hr
  have hcast : (r.lossUnits : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have h := (hf.2 p hp (hl.trans hcast)).trans hxp
  simpa [hx] using h

theorem first_interval (lower upper : Blocks) (C : Trace) (q : ℚ) (l u : Int)
    (hc : IsCompact C) (hl : Covers lower C) (hu : Witnesses upper C)
    (ql : query lower q = some l) (qu : query upper q = some u) :
    ∃ x, traceQuery C hc q = some x ∧ (l : ℝ) ≤ x ∧ x ≤ (u : ℝ) := by
  obtain ⟨x, hf⟩ := first_exists C q hc (witness_attains upper C q u hu qu)
  exact ⟨x, (traceQuery_some_iff C hc q x).mpr hf,
    cover_first_lower lower C q l x hl ql hf,
    witness_first_upper upper C q u x hu qu hf⟩

inductive Status where
  | nonAttainment | guaranteed | notEstablished
  deriving DecidableEq, Repr

def status (lower upper : Option Int) : Status :=
  match lower, upper with
  | none, _ => .nonAttainment
  | some _, some _ => .guaranteed
  | some _, none => .notEstablished

noncomputable def epoch (E left right x2 : ℝ) : ℝ := E * (x2 / 2 - left) / (right - left)

theorem epoch_sub (E left right a b : ℝ) :
    epoch E left right a - epoch E left right b =
      E * (a - b) / (2 * (right - left)) := by
  by_cases hd : right - left = 0
  · simp [epoch, hd]
  · unfold epoch
    field_simp [hd]
    <;> ring

theorem ratio_bounds (a d d0 d1 : ℝ) (h0 : 0 < d0) (hd : d0 ≤ d) (h1 : d ≤ d1) :
    min (a / d0) (a / d1) ≤ a / d ∧ a / d ≤ max (a / d0) (a / d1) := by
  have hdpos : 0 < d := lt_of_lt_of_le h0 hd
  have h1pos : 0 < d1 := lt_of_lt_of_le hdpos h1
  by_cases ha : 0 ≤ a
  · constructor
    · apply (min_le_right _ _).trans
      apply (div_le_div_iff₀ h1pos hdpos).mpr
      nlinarith
    · apply le_trans _ (le_max_left _ _)
      apply (div_le_div_iff₀ hdpos h0).mpr
      nlinarith
  · have ha' : a ≤ 0 := le_of_not_ge ha
    constructor
    · apply (min_le_left _ _).trans
      apply (div_le_div_iff₀ h0 hdpos).mpr
      nlinarith
    · apply le_trans _ (le_max_right _ _)
      apply (div_le_div_iff₀ hdpos h1pos).mpr
      nlinarith

/-- The origin cancels because the two methods use one horizontal calibration. -/
theorem epoch_difference_bounds (E left right a b l u : ℝ)
    (hE : 0 ≤ E) (hd0 : 725 ≤ right - left) (hd1 : right - left ≤ 729)
    (hl : l ≤ a - b) (hu : a - b ≤ u) :
    min (E * l / 1450) (E * l / 1458) ≤ epoch E left right a - epoch E left right b ∧
    epoch E left right a - epoch E left right b ≤ max (E * u / 1450) (E * u / 1458) := by
  rw [epoch_sub]
  have hd : 0 < 2 * (right - left) := by linarith
  have dl : (1450 : ℝ) ≤ 2 * (right - left) := by linarith
  have du : 2 * (right - left) ≤ (1458 : ℝ) := by linarith
  have hlo := (ratio_bounds (E * l) _ 1450 1458 (by norm_num) dl du).1
  have hup := (ratio_bounds (E * u) _ 1450 1458 (by norm_num) dl du).2
  constructor
  · apply hlo.trans
    exact (div_le_div_iff_of_pos_right hd).mpr (mul_le_mul_of_nonneg_left hl hE)
  · apply le_trans _ hup
    exact (div_le_div_iff_of_pos_right hd).mpr (mul_le_mul_of_nonneg_left hu hE)

/-- Finite outer epoch interval, candidate minus baseline; undefined if either lacks a witness. -/
def difference (E : ℚ) (cl cu bl bu : Option Int) : Option (ℚ × ℚ) :=
  match cl, cu, bl, bu with
  | some l, some u, some l', some u' =>
    some (min (E * (l - u') / 1450) (E * (l - u') / 1458),
      max (E * (u - l') / 1450) (E * (u - l') / 1458))
  | _, _, _, _ => none

/-- A finite computed interval bounds the two exact trace queries. -/
theorem difference_sound (lc uc lb ub : Blocks) (C B : Trace) (q E : ℚ)
    (hc : IsCompact C) (hb : IsCompact B)
    (hcl : Covers lc C) (hcu : Witnesses uc C)
    (hbl : Covers lb B) (hbu : Witnesses ub B)
    (cl cu bl bu : Int)
    (qcl : query lc q = some cl) (qcu : query uc q = some cu)
    (qbl : query lb q = some bl) (qbu : query ub q = some bu)
    (left right : ℝ) (hE : 0 ≤ E)
    (hd0 : 725 ≤ right - left) (hd1 : right - left ≤ 729) :
    ∃ x y, traceQuery C hc q = some x ∧ traceQuery B hb q = some y ∧
      min ((E : ℝ) * (cl - bu) / 1450) ((E : ℝ) * (cl - bu) / 1458) ≤
        epoch E left right x - epoch E left right y ∧
      epoch E left right x - epoch E left right y ≤
        max ((E : ℝ) * (cu - bl) / 1450) ((E : ℝ) * (cu - bl) / 1458) := by
  obtain ⟨x, hx, hxl, hxu⟩ := first_interval lc uc C q cl cu hc hcl hcu qcl qcu
  obtain ⟨y, hy, hyl, hyu⟩ := first_interval lb ub B q bl bu hb hbl hbu qbl qbu
  have he : (0 : ℝ) ≤ (E : ℝ) := by exact_mod_cast hE
  have hd := epoch_difference_bounds E left right x y
    ((cl : ℝ) - (bu : ℝ)) ((cu : ℝ) - (bl : ℝ)) he hd0 hd1
    (by linarith) (by linarith)
  exact ⟨x, y, hx, hy, hd.1, hd.2⟩

theorem difference_value_sound (lc uc lb ub : Blocks) (C B : Trace) (q E lo hi : ℚ)
    (hc : IsCompact C) (hb : IsCompact B)
    (hcl : Covers lc C) (hcu : Witnesses uc C)
    (hbl : Covers lb B) (hbu : Witnesses ub B)
    (value : difference E (query lc q) (query uc q) (query lb q) (query ub q) =
      some (lo, hi))
    (left right : ℝ) (hE : 0 ≤ E)
    (hd0 : 725 ≤ right - left) (hd1 : right - left ≤ 729) :
    ∃ x y, traceQuery C hc q = some x ∧ traceQuery B hb q = some y ∧
      (lo : ℝ) ≤ epoch E left right x - epoch E left right y ∧
      epoch E left right x - epoch E left right y ≤ (hi : ℝ) := by
  cases h1 : query lc q with
  | none => simp [h1, difference] at value
  | some cl =>
    cases h2 : query uc q with
    | none => simp [h1, h2, difference] at value
    | some cu =>
      cases h3 : query lb q with
      | none => simp [h1, h2, h3, difference] at value
      | some bl =>
        cases h4 : query ub q with
        | none => simp [h1, h2, h3, h4, difference] at value
        | some bu =>
          simp only [h1, h2, h3, h4, difference, Option.some.injEq, Prod.mk.injEq] at value
          obtain ⟨x, y, hx, hy, hl, hu⟩ := difference_sound lc uc lb ub C B q E
            hc hb hcl hcu hbl hbu cl cu bl bu h1 h2 h3 h4 left right hE hd0 hd1
          refine ⟨x, y, hx, hy, ?_, ?_⟩
          · have heq : ((min (E * (cl - bu) / 1450) (E * (cl - bu) / 1458) : ℚ) : ℝ) =
                (lo : ℝ) := congrArg (fun z : ℚ => (z : ℝ)) value.1
            push_cast at heq
            rw [← heq]
            exact hl
          · have heq : ((max (E * (cu - bl) / 1450) (E * (cu - bl) / 1458) : ℚ) : ℝ) =
                (hi : ℝ) := congrArg (fun z : ℚ => (z : ℝ)) value.2
            push_cast at heq
            rw [← heq]
            exact hu

end AdamW.ReportedTrainingDisplay
