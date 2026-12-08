import ModernTop1
import NN.Spec.Core.FloatInstances

/-!
Exact interpretation of stored binary32 output scores for the existing Top1
measurement.

Each stored score is decoded by FloatLib's `ExecFloat.Binary.toRat?`. A finite
word gives its exact rational value; a NaN or an infinity gives `none`, and a
row containing such an entry receives the existing `nonfinite` status. A
decoded row keeps its length, entry order and exact values, and is passed
unchanged to `ModernTop1.rowTop1`, which applies its own class-count checks.

On a successfully decoded row, the pinned `Metrics.Internal.maxIndex?` scan
over the binary values returns the same index as the same scan over their
exact rational values. The binary comparison used by that scan is FloatLib's
IEEE numerical comparison. No order on all binary values is assumed: the
transfer uses strict comparison only between finite values, where it agrees
with the order of the decoded rationals. Signed zeros decode to the same
rational, so neither is a strict improvement over the other.

These statements interpret output values only. They do not relate binary
arithmetic inside a network to exact arithmetic, and they do not establish
native or GPU agreement, finiteness of every model output, data association,
execution provenance or any empirical comparison.
-/

namespace ModernBinaryTop1

open Spec TorchLean TorchLean.Tensor
open FloatLib.Floats (ExecFloat)
open FloatLib.Floats.Formats.BinaryInterchange (Model)

/-- IEEE binary32 in FloatLib's configured software representation. -/
abbrev Binary32 := ExecFloat.Binary 8 23

/-- The exact value of one stored score under FloatLib's decoder. -/
def scoreValue? (score : Binary32) : Option ℚ :=
  ExecFloat.Binary.toRat? score

/-! ## Positionwise partial decoding -/

/-- Decode every list entry in order. The result is `none` as soon as one
entry cannot be decoded; no entry is skipped, replaced or reordered. -/
def decodeAll {α β : Type} (decode : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
      match decode x with
      | none => none
      | some y =>
          match decodeAll decode xs with
          | none => none
          | some ys => some (y :: ys)

theorem decodeAll_nil {α β : Type} (decode : α → Option β) :
    decodeAll decode [] = some [] := rfl

theorem decodeAll_cons_some {α β : Type} {decode : α → Option β} {x : α}
    {xs : List α} {y : β} {ys : List β}
    (hx : decode x = some y) (hxs : decodeAll decode xs = some ys) :
    decodeAll decode (x :: xs) = some (y :: ys) := by
  first
    | (simp only [decodeAll, hx, hxs]; done)
    | (simp [decodeAll, hx, hxs]; done)

theorem decodeAll_cons_none_head {α β : Type} {decode : α → Option β} {x : α}
    {xs : List α} (hx : decode x = none) :
    decodeAll decode (x :: xs) = none := by
  first
    | (simp only [decodeAll, hx]; done)
    | (simp [decodeAll, hx]; done)

theorem decodeAll_cons_none_tail {α β : Type} {decode : α → Option β} {x : α}
    {xs : List α} (hxs : decodeAll decode xs = none) :
    decodeAll decode (x :: xs) = none := by
  cases hx : decode x with
  | none => exact decodeAll_cons_none_head hx
  | some y =>
      first
        | (simp only [decodeAll, hx, hxs]; done)
        | (simp [decodeAll, hx, hxs]; done)

/-- A successful decode of a nonempty list decodes its head and its tail. -/
theorem decodeAll_cons_eq_some {α β : Type} {decode : α → Option β} {x : α}
    {xs : List α} {out : List β} (h : decodeAll decode (x :: xs) = some out) :
    ∃ y ys, decode x = some y ∧ decodeAll decode xs = some ys ∧ out = y :: ys := by
  cases hx : decode x with
  | none =>
      rw [decodeAll_cons_none_head hx] at h
      cases h
  | some y =>
      cases hxs : decodeAll decode xs with
      | none =>
          rw [decodeAll_cons_none_tail hxs] at h
          cases h
      | some ys =>
          rw [decodeAll_cons_some hx hxs] at h
          exact ⟨y, ys, rfl, rfl, (Option.some.inj h).symm⟩

/-- Successful decoding preserves the number of entries. -/
theorem decodeAll_length {α β : Type} {decode : α → Option β} :
    ∀ (xs : List α) (ys : List β), decodeAll decode xs = some ys →
      ys.length = xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro ys h
      rw [decodeAll_nil] at h
      cases h
      rfl
  | cons x xs ih =>
      intro ys h
      obtain ⟨y, ys', _, htail, rfl⟩ := decodeAll_cons_eq_some h
      simp [ih ys' htail]

/-- Successful decoding gives each position exactly the decoded value of the
entry at that same position. -/
theorem decodeAll_getElem {α β : Type} {decode : α → Option β} :
    ∀ (xs : List α) (ys : List β), decodeAll decode xs = some ys →
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        decode xs[i] = some ys[i] := by
  intro xs
  induction xs with
  | nil =>
      intro ys _ i hx _
      simp at hx
  | cons x xs ih =>
      intro ys h i hx hy
      obtain ⟨y, ys', hhead, htail, rfl⟩ := decodeAll_cons_eq_some h
      cases i with
      | zero => simpa using hhead
      | succ k =>
          have hk : k < xs.length := by simpa using hx
          have hk' : k < ys'.length := by simpa using hy
          simpa using ih ys' htail k hk hk'

/-- An entry that cannot be decoded makes the whole decode fail. -/
theorem decodeAll_eq_none_of_getElem {α β : Type} {decode : α → Option β} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length), decode xs[i] = none →
      decodeAll decode xs = none := by
  intro xs
  induction xs with
  | nil =>
      intro i hi _
      simp at hi
  | cons x xs ih =>
      intro i hi hnone
      cases i with
      | zero =>
          have hx : decode x = none := by simpa using hnone
          exact decodeAll_cons_none_head hx
      | succ k =>
          have hk : k < xs.length := by simpa using hi
          have htail : decodeAll decode xs = none := ih k hk (by simpa using hnone)
          exact decodeAll_cons_none_tail htail

/-- A failed decode has an entry that cannot be decoded. -/
theorem exists_getElem_of_decodeAll_eq_none {α β : Type} {decode : α → Option β} :
    ∀ (xs : List α), decodeAll decode xs = none →
      ∃ (i : Nat) (hi : i < xs.length), decode xs[i] = none := by
  intro xs
  induction xs with
  | nil =>
      intro h
      rw [decodeAll_nil] at h
      cases h
  | cons x xs ih =>
      intro h
      cases hx : decode x with
      | none => exact ⟨0, by simp, by simpa using hx⟩
      | some y =>
          cases hxs : decodeAll decode xs with
          | none =>
              obtain ⟨i, hi, hnone⟩ := ih hxs
              exact ⟨i + 1, by simpa using hi, by simpa using hnone⟩
          | some ys =>
              rw [decodeAll_cons_some hx hxs] at h
              cases h

/-- Decoding fails exactly when some entry cannot be decoded. -/
theorem decodeAll_eq_none_iff {α β : Type} (decode : α → Option β) (xs : List α) :
    decodeAll decode xs = none ↔
      ∃ (i : Nat) (hi : i < xs.length), decode xs[i] = none :=
  ⟨exists_getElem_of_decodeAll_eq_none xs,
    fun ⟨i, hi, hnone⟩ => decodeAll_eq_none_of_getElem xs i hi hnone⟩

/-! ## The pinned first-maximum scan -/

/-- The state transition of the pinned `Metrics.Internal.maxIndex?`: the
state is the next index, the selected index and the selected value. The
selected entry changes only on a strict improvement. -/
def scanStep {α : Type} [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    (state : Nat × Nat × α) (value : α) : Nat × Nat × α :=
  let (index, bestIndex, bestValue) := state
  if value > bestValue then (index + 1, index, value)
  else (index + 1, bestIndex, bestValue)

theorem scanStep_of_gt {α : Type} [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    {index bestIndex : Nat} {best value : α} (h : value > best) :
    scanStep (index, bestIndex, best) value = (index + 1, index, value) := by
  first
    | exact if_pos h
    | (simp only [scanStep, if_pos h]; done)

theorem scanStep_of_not_gt {α : Type} [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    {index bestIndex : Nat} {best value : α} (h : ¬ value > best) :
    scanStep (index, bestIndex, best) value = (index + 1, bestIndex, best) := by
  first
    | exact if_neg h
    | (simp only [scanStep, if_neg h]; done)

theorem maxIndex_nil {α : Type} [LT α] [DecidableRel ((· > ·) : α → α → Prop)] :
    Metrics.Internal.maxIndex? ([] : List α).toArray = none := rfl

/-- On nonempty storage, the pinned scan returns the selected index of the
strict-improvement fold started at the first entry. -/
theorem maxIndex_cons {α : Type} [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    (x0 : α) (rest : List α) :
    Metrics.Internal.maxIndex? (x0 :: rest).toArray =
      some ((x0 :: rest).foldl scanStep (0, 0, x0)).2.1 := by
  unfold Metrics.Internal.maxIndex?
  simp only [List.getElem?_toArray, List.getElem?_cons_zero]
  rw [← Array.foldl_toList]
  rfl

/-- Simulation of the scan through a partial decoder that reflects strict
comparison between decodable values. Both folds keep the same next index
and selected index at every step, and their selected values remain related
by the decoder. -/
theorem scan_decodeAll {α β : Type}
    [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    [LT β] [DecidableRel ((· > ·) : β → β → Prop)]
    (decode : α → Option β)
    (hreflect : ∀ (a a' : α) (b b' : β), decode a = some b → decode a' = some b' →
      (a > a' ↔ b > b')) :
    ∀ (xs : List α) (ys : List β), decodeAll decode xs = some ys →
      ∀ (index bestIndex : Nat) (best : α) (best' : β), decode best = some best' →
        ∃ (index' bestIndex' : Nat) (final : α) (final' : β),
          decode final = some final' ∧
          xs.foldl scanStep (index, bestIndex, best) = (index', bestIndex', final) ∧
          ys.foldl scanStep (index, bestIndex, best') = (index', bestIndex', final') := by
  intro xs
  induction xs with
  | nil =>
      intro ys h index bestIndex best best' hbest
      rw [decodeAll_nil] at h
      cases h
      exact ⟨index, bestIndex, best, best', hbest, rfl, rfl⟩
  | cons x xs ih =>
      intro ys h index bestIndex best best' hbest
      obtain ⟨y, ys', hx, htail, rfl⟩ := decodeAll_cons_eq_some h
      have hiff : x > best ↔ y > best' := hreflect x best y best' hx hbest
      by_cases hgt : x > best
      · have hgt' : y > best' := hiff.mp hgt
        obtain ⟨i, j, f, f', hf, hxs, hys⟩ := ih ys' htail (index + 1) index x y hx
        refine ⟨i, j, f, f', hf, ?_, ?_⟩
        · rw [List.foldl_cons, scanStep_of_gt hgt]
          exact hxs
        · rw [List.foldl_cons, scanStep_of_gt hgt']
          exact hys
      · have hgt' : ¬ y > best' := fun h' => hgt (hiff.mpr h')
        obtain ⟨i, j, f, f', hf, hxs, hys⟩ :=
          ih ys' htail (index + 1) bestIndex best best' hbest
        refine ⟨i, j, f, f', hf, ?_, ?_⟩
        · rw [List.foldl_cons, scanStep_of_not_gt hgt]
          exact hxs
        · rw [List.foldl_cons, scanStep_of_not_gt hgt']
          exact hys

/-- The pinned scan selects the same index on the stored values and on their
decoded values, for any decoder that reflects strict comparison between
decodable values. -/
theorem maxIndex_eq_of_decodeAll {α β : Type}
    [LT α] [DecidableRel ((· > ·) : α → α → Prop)]
    [LT β] [DecidableRel ((· > ·) : β → β → Prop)]
    (decode : α → Option β)
    (hreflect : ∀ (a a' : α) (b b' : β), decode a = some b → decode a' = some b' →
      (a > a' ↔ b > b'))
    (xs : List α) (ys : List β) (h : decodeAll decode xs = some ys) :
    Metrics.Internal.maxIndex? xs.toArray = Metrics.Internal.maxIndex? ys.toArray := by
  cases xs with
  | nil =>
      rw [decodeAll_nil] at h
      cases h
      calc Metrics.Internal.maxIndex? ([] : List α).toArray = none := maxIndex_nil
        _ = Metrics.Internal.maxIndex? ([] : List β).toArray := maxIndex_nil.symm
  | cons x rest =>
      obtain ⟨y, rest', hx, _, rfl⟩ := decodeAll_cons_eq_some h
      obtain ⟨i, j, f, f', _, hxs, hys⟩ :=
        scan_decodeAll decode hreflect (x :: rest) (y :: rest') h 0 0 x y hx
      calc Metrics.Internal.maxIndex? (x :: rest).toArray
          = some ((x :: rest).foldl scanStep (0, 0, x)).2.1 := maxIndex_cons x rest
        _ = some j := by rw [hxs]
        _ = some ((y :: rest').foldl scanStep (0, 0, y)).2.1 := by rw [hys]
        _ = Metrics.Internal.maxIndex? (y :: rest').toArray := (maxIndex_cons y rest').symm

/-! ## Binary32 comparison on finite values -/

/-- Between finite binary32 values, FloatLib's strict comparison is strict
comparison of their exact rational values. -/
theorem lt_iff_of_toRat? {a b : Binary32} {p q : ℚ}
    (ha : ExecFloat.Binary.toRat? a = some p)
    (hb : ExecFloat.Binary.toRat? b = some q) :
    a < b ↔ p < q := by
  have ha' : Model.toRat? (ExecFloat.Binary.toModel a) = some p := ha
  have hb' : Model.toRat? (ExecFloat.Binary.toModel b) = some q := hb
  have hfa := Model.Algebraic.isFinite_of_toRat?_eq_some ha'
  have hfb := Model.Algebraic.isFinite_of_toRat?_eq_some hb'
  have hra := Model.Algebraic.toReal_of_toRat?_eq_some ha'
  have hrb := Model.Algebraic.toReal_of_toRat?_eq_some hb'
  calc a < b ↔ Model.compare (ExecFloat.Binary.toModel a)
        (ExecFloat.Binary.toModel b) = some .lt :=
        ExecFloat.Binary.lt_iff_compare_eq_lt
    _ ↔ Model.toReal (ExecFloat.Binary.toModel a) <
        Model.toReal (ExecFloat.Binary.toModel b) :=
        Model.compare_eq_some_lt_iff_toReal_lt_of_isFinite _ _ hfa hfb
    _ ↔ (p : ℝ) < (q : ℝ) := by rw [hra, hrb]
    _ ↔ p < q := by
        first
          | exact Rat.cast_lt
          | norm_cast

/-- The reversed comparison used by the scan. -/
theorem gt_iff_of_toRat? {a b : Binary32} {p q : ℚ}
    (ha : ExecFloat.Binary.toRat? a = some p)
    (hb : ExecFloat.Binary.toRat? b = some q) :
    a > b ↔ p > q :=
  lt_iff_of_toRat? hb ha

/-- Finite values with the same exact value tie: neither is strictly smaller.
In particular this applies to the two signed zeros. -/
theorem not_lt_of_toRat?_eq {a b : Binary32} {q : ℚ}
    (ha : ExecFloat.Binary.toRat? a = some q)
    (hb : ExecFloat.Binary.toRat? b = some q) :
    ¬ a < b :=
  fun h => lt_irrefl q ((lt_iff_of_toRat? ha hb).mp h)

theorem scoreValue_reflects (a a' : Binary32) (b b' : ℚ)
    (ha : scoreValue? a = some b) (ha' : scoreValue? a' = some b') :
    a > a' ↔ b > b' :=
  gt_iff_of_toRat? ha ha'

/-- Decoding fails exactly on values that are not finite. -/
theorem toRat?_eq_none_iff (score : Binary32) :
    ExecFloat.Binary.toRat? score = none ↔
      ExecFloat.Binary.isFinite score = false := by
  change Model.toRat? (ExecFloat.Binary.toModel score) = none ↔
    Model.isFinite (ExecFloat.Binary.toModel score) = false
  generalize ExecFloat.Binary.toModel score = m
  rw [← Model.toDyadic?_isSome_eq_isFinite m]
  unfold Model.toRat?
  cases Model.toDyadic? m <;> simp

/-- Decoding fails exactly on NaN and infinity. -/
theorem toRat?_eq_none_iff_isNaN_or_isInfinite (score : Binary32) :
    ExecFloat.Binary.toRat? score = none ↔
      ExecFloat.Binary.isNaN score = true ∨
        ExecFloat.Binary.isInfinite score = true := by
  rw [toRat?_eq_none_iff]
  change Model.isFinite (ExecFloat.Binary.toModel score) = false ↔
    Model.isNaN (ExecFloat.Binary.toModel score) = true ∨
      Model.isInf (ExecFloat.Binary.toModel score) = true
  generalize ExecFloat.Binary.toModel score = m
  constructor
  · intro hfinite
    cases hnan : Model.isNaN m with
    | true => exact Or.inl rfl
    | false =>
        cases hinf : Model.isInf m with
        | true => exact Or.inr rfl
        | false =>
            have h :=
              Model.isFinite_eq_true_of_isNaN_eq_false_of_isInf_eq_false m hnan hinf
            rw [hfinite] at h
            cases h
  · intro h
    cases hfinite : Model.isFinite m with
    | false => rfl
    | true =>
        have hnan := Model.isNaN_eq_false_of_isFinite_eq_true m hfinite
        have hinf := Model.isInf_eq_false_of_isFinite_eq_true m hfinite
        rw [hnan, hinf] at h
        simp at h

/-! ## Decoding stored score rows -/

/-- Decode the stored scores in storage order with FloatLib's exact decoder. -/
def decodeScores (values : Array Binary32) : Option (Array ℚ) :=
  (decodeAll scoreValue? values.toList).map List.toArray

theorem decodeScores_eq_some {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) :
    ∃ ys, decodeAll scoreValue? values.toList = some ys ∧ ys.toArray = decoded := by
  unfold decodeScores at h
  exact Option.map_eq_some_iff.mp h

/-- Successful decoding preserves the number of stored scores. -/
theorem decodeScores_size {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) : decoded.size = values.size := by
  obtain ⟨ys, hys, rfl⟩ := decodeScores_eq_some h
  rw [List.size_toArray, decodeAll_length values.toList ys hys, Array.length_toList]

/-- Successful decoding stores at each position the exact value of the binary
score at that same position. -/
theorem decodeScores_getElem {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) (i : Nat) (hi : i < values.size) :
    ExecFloat.Binary.toRat? values[i] =
      some (decoded[i]'(by rw [decodeScores_size h]; exact hi)) := by
  obtain ⟨ys, hys, rfl⟩ := decodeScores_eq_some h
  have hlen := decodeAll_length values.toList ys hys
  have hx : i < values.toList.length := by simpa using hi
  have hy : i < ys.length := by rw [hlen]; exact hx
  have hentry := decodeAll_getElem values.toList ys hys i hx hy
  first
    | exact hentry
    | simpa [scoreValue?] using hentry

/-- Decoding fails exactly when some stored score is NaN or infinite. -/
theorem decodeScores_eq_none_iff (values : Array Binary32) :
    decodeScores values = none ↔
      ∃ (i : Nat) (hi : i < values.size), ExecFloat.Binary.toRat? values[i] = none := by
  unfold decodeScores
  rw [Option.map_eq_none_iff, decodeAll_eq_none_iff]
  constructor
  · rintro ⟨i, hi, hnone⟩
    exact ⟨i, by simpa using hi, hnone⟩
  · rintro ⟨i, hi, hnone⟩
    exact ⟨i, by simpa using hi, hnone⟩

/-- The pinned scan selects the same index on the binary scores as on their
exact decoded values. -/
theorem maxIndex_decodeScores {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) :
    Metrics.Internal.maxIndex? values = Metrics.Internal.maxIndex? decoded := by
  obtain ⟨ys, hys, rfl⟩ := decodeScores_eq_some h
  have hscan :=
    maxIndex_eq_of_decodeAll scoreValue? scoreValue_reflects values.toList ys hys
  first
    | exact hscan
    | simpa only [Array.toArray_toList] using hscan

/-! ## Rows for the existing Top1 interface -/

/-- A stored binary32 score row for `ModernTop1.rowTop1`. A score that cannot
be decoded rejects the whole row with the existing nonfinite status; otherwise
the exact decoded row, with its original class count, is passed unchanged. -/
def scoreRow (values : Array Binary32) : ModernTop1.ScoreRow :=
  match decodeScores values with
  | none => .nonfinite
  | some decoded => .scores decoded

/-- A ten-class binary32 output tensor, read through its row-major storage. -/
def tensorRow (scores : Tensor Binary32 [10]) : ModernTop1.ScoreRow :=
  scoreRow (Tensor.to scores (Array Binary32))

theorem scoreRow_of_decode {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) :
    scoreRow values = .scores decoded := by
  first
    | (simp only [scoreRow, h]; done)
    | (simp [scoreRow, h]; done)

theorem scoreRow_of_none {values : Array Binary32} (h : decodeScores values = none) :
    scoreRow values = .nonfinite := by
  first
    | (simp only [scoreRow, h]; done)
    | (simp [scoreRow, h]; done)

/-- On a decoded row, Top1 is evaluated on the exact decoded scores. -/
theorem rowTop1_scoreRow_of_decode {values : Array Binary32} {decoded : Array ℚ}
    (h : decodeScores values = some decoded) :
    ModernTop1.rowTop1 (scoreRow values) = ModernTop1.rowTop1 (.scores decoded) := by
  rw [scoreRow_of_decode h]

theorem rowTop1_scoreRow_of_none {values : Array Binary32}
    (h : decodeScores values = none) :
    ModernTop1.rowTop1 (scoreRow values) = .error .nonfinite := by
  calc ModernTop1.rowTop1 (scoreRow values) = ModernTop1.rowTop1 .nonfinite := by
        rw [scoreRow_of_none h]
    _ = .error .nonfinite := rfl

/-- One NaN or infinite stored score rejects the row as nonfinite. -/
theorem rowTop1_scoreRow_of_nonfinite {values : Array Binary32} (i : Nat)
    (hi : i < values.size) (hnone : ExecFloat.Binary.toRat? values[i] = none) :
    ModernTop1.rowTop1 (scoreRow values) = .error .nonfinite :=
  rowTop1_scoreRow_of_none ((decodeScores_eq_none_iff values).mpr ⟨i, hi, hnone⟩)

/-- A finite row of the wrong length reports its original class count. -/
theorem rowTop1_scoreRow_wrongClassCount {values : Array Binary32}
    {decoded : Array ℚ} (h : decodeScores values = some decoded)
    (hzero : values.size ≠ 0) (hten : values.size ≠ 10) :
    ModernTop1.rowTop1 (scoreRow values) = .error (.wrongClassCount values.size) := by
  have hsize := decodeScores_size h
  have h0 : ¬ decoded.size = 0 := by rw [hsize]; exact hzero
  have h10 : ¬ decoded.size = 10 := by rw [hsize]; exact hten
  rw [scoreRow_of_decode h]
  simp only [ModernTop1.rowTop1, dif_neg h0, dif_neg h10]
  rw [hsize]

/-! ## The ten-class Top1 connection -/

/-- The row-major storage of a ten-class binary32 tensor has ten entries. -/
theorem tensorStorage_size (scores : Tensor Binary32 [10]) :
    (Tensor.to scores (Array Binary32)).size = 10 := by
  simpa [Tensor.to_array_eq_data, Shape.internalSize_eq, Shape.size] using
    (TorchLean.Tensor.Internal.Rep.data_size scores)

/-- Equal pinned scans on the stored binary tensor and an exact tensor give
equal tensor-level selections. -/
theorem argmax_eq_tensorTop1 (scores : Tensor Binary32 [10]) (t : Tensor ℚ [10])
    (hscan : Metrics.Internal.maxIndex? (Tensor.to scores (Array Binary32)) =
      Metrics.Internal.maxIndex? (Tensor.to t (Array ℚ))) :
    Metrics.argmax? scores = ModernTop1.tensorTop1? t := by
  unfold ModernTop1.tensorTop1? Metrics.argmax?
  rw [hscan]
  try rfl

/-- A ten-entry exact row reaches the existing tensor selection. -/
theorem rowTop1_scores_of_tensorTop1 {decoded : Array ℚ} (hsize : decoded.size = 10)
    {selected : Fin 10}
    (hsel : ModernTop1.tensorTop1?
      (Tensor.castShape (Tensor.from decoded) (by simp [hsize]) : Tensor ℚ [10]) =
        some selected) :
    ModernTop1.rowTop1 (.scores decoded) = .ok selected := by
  have hne : ¬ decoded.size = 0 := by omega
  first
    | (simp only [ModernTop1.rowTop1, dif_neg hne, dif_pos hsize, hsel]; done)
    | (simp [ModernTop1.rowTop1, hne, hsize, hsel]; done)

/-- For a ten-class binary32 output whose stored scores are all finite, the
pinned TorchLean argmax on the binary tensor and the existing Top1 decision on
the exact decoded row select the same class. -/
theorem tensorRow_top1 (scores : Tensor Binary32 [10]) {decoded : Array ℚ}
    (h : decodeScores (Tensor.to scores (Array Binary32)) = some decoded) :
    ∃ selected : Fin 10,
      Metrics.argmax? scores = some selected ∧
        ModernTop1.rowTop1 (tensorRow scores) = .ok selected := by
  have hsize : decoded.size = 10 :=
    (decodeScores_size h).trans (tensorStorage_size scores)
  obtain ⟨selected, hsel⟩ := ModernTop1.tensorTop1_exists
    (Tensor.castShape (Tensor.from decoded) (by simp [hsize]) : Tensor ℚ [10])
  have hscan : Metrics.Internal.maxIndex? (Tensor.to scores (Array Binary32)) =
      Metrics.Internal.maxIndex?
        (Tensor.to (Tensor.castShape (Tensor.from decoded) (by simp [hsize]) :
          Tensor ℚ [10]) (Array ℚ)) := by
    rw [maxIndex_decodeScores h, Tensor.to_array_castShape, Tensor.to_array_from_array]
  refine ⟨selected, (argmax_eq_tensorTop1 scores _ hscan).trans hsel, ?_⟩
  have hrow : tensorRow scores = .scores decoded := scoreRow_of_decode h
  rw [hrow]
  exact rowTop1_scores_of_tensorTop1 hsize hsel

/-- A ten-class binary32 row fails the existing Top1 interface exactly when
some stored score is NaN or infinite, and the failure is the nonfinite
status. -/
theorem tensorRow_fails_iff (scores : Tensor Binary32 [10]) :
    (∃ err, ModernTop1.rowTop1 (tensorRow scores) = .error err) ↔
      decodeScores (Tensor.to scores (Array Binary32)) = none := by
  constructor
  · rintro ⟨err, herr⟩
    cases hdec : decodeScores (Tensor.to scores (Array Binary32)) with
    | none => rfl
    | some decoded =>
        obtain ⟨selected, _, hok⟩ := tensorRow_top1 scores hdec
        rw [hok] at herr
        cases herr
  · intro hnone
    exact ⟨.nonfinite, rowTop1_scoreRow_of_none hnone⟩

end ModernBinaryTop1
