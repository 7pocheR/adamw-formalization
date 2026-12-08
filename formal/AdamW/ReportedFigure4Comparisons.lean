import AdamW.ExecutionPaperInputs

/-!
# Figure 4 terminal error differences

Only four missing observations are added. Their readings are the corrected
exact rational intervals in `adamw/evidence/reported-interval-bounds-20261025.json`.
The existing Adam and AdamW observations and `curveEndMeaning` are unchanged.
Every conditional comparison retains equalities to the designated quantities.
Differences are candidate minus baseline in percentage points, not fractions.

These are displayed endpoints at 1800 epochs (CIFAR-10, Top-1) or 150 epochs
(ImageNet32x32, Top-5). Method labels and source association do not establish
execution, configuration selection, seed aggregation or source interpretation.
The restrictions of the existing exact quantity remain in force; see
`adamw/docs/reported-figure4-comparisons.md`. No competitiveness threshold,
anytime conclusion, statistical inference or causal interpretation is added.
-/

namespace AdamW.ReportedFigure4Comparisons

open AdamW.Execution AdamW.Execution.Paper

/-- RV-F4-L-END-SGDW: the green triangle curve at epoch 1800.
The CIFAR restart curves end at 1500 and are not included at this budget. -/
def f4LeftSgdwEnd : ReportedObservation :=
  ⟨⟨paper, restartsFile, restartsSha,
      "Figure 4, left, SGDW curve (green, triangle markers): end value at epoch 1800"⟩,
    curveEndMeaning .top1 .sgdw decoupled cifar10Test 1800,
    .figure (29091 / 10000) (29379 / 10000) (by norm_num) curveEndReading⟩

/-- RV-F4-R-END-SGDW: the green diamond curve at epoch 150, inset. -/
def f4RightSgdwEnd : ReportedObservation :=
  ⟨⟨paper, restartsImageNetFile, restartsImageNetSha,
      "Figure 4, right, enlarged inset, SGDW curve (green, diamond markers): end value at epoch 150"⟩,
    curveEndMeaning .top5 .sgdw decoupled imagenet32Test 150,
    .figure (30959 / 2000) (77883 / 5000) (by norm_num) curveEndReading⟩

/-- RV-F4-R-END-ADAMWR: the black square curve at epoch 150, inset.
The label does not supply a restart period or a normalization choice. -/
def f4RightAdamwrEnd : ReportedObservation :=
  ⟨⟨paper, restartsImageNetFile, restartsImageNetSha,
      "Figure 4, right, enlarged inset, AdamWR curve (black, square markers): end value at epoch 150"⟩,
    curveEndMeaning .top5 .adamwr decoupled imagenet32Test 150,
    .figure (9646 / 625) (155613 / 10000) (by norm_num) curveEndReading⟩

/-- RV-F4-R-END-SGDWR: the red triangle curve at epoch 150, inset. -/
def f4RightSgdwrEnd : ReportedObservation :=
  ⟨⟨paper, restartsImageNetFile, restartsImageNetSha,
      "Figure 4, right, enlarged inset, SGDWR curve (red, triangle markers): end value at epoch 150"⟩,
    curveEndMeaning .top5 .sgdwr decoupled imagenet32Test 150,
    .figure (76479 / 5000) (154083 / 10000) (by norm_num) curveEndReading⟩

/-- CIFAR-10 at 1800 epochs: AdamW minus SGDW, Top-1 percentage points. -/
theorem cifar_adamw_minus_sgdw (adamw sgdw : DesignatedRuns)
    (hw : ReportedHolds f4LeftAdamwEnd adamw.runs)
    (hs : ReportedHolds f4LeftSgdwEnd sgdw.runs) :
    ∃ qw qs : ℚ, f4LeftAdamwEnd.meaning.quantity adamw.runs = some qw ∧
      f4LeftSgdwEnd.meaning.quantity sgdw.runs = some qs ∧
      (173 / 1000 : ℚ) ≤ qw - qs ∧ qw - qs ≤ 1153 / 5000 ∧ qs < qw := by
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qw, qs, hqw, hqs, by linarith, by linarith, by linarith⟩

/-- ImageNet32x32 at 150 epochs: AdamW minus SGDW, Top-5 percentage points. -/
theorem imagenet_adamw_minus_sgdw (adamw sgdw : DesignatedRuns)
    (hw : ReportedHolds f4RightAdamwEnd adamw.runs)
    (hs : ReportedHolds f4RightSgdwEnd sgdw.runs) :
    ∃ qw qs : ℚ, f4RightAdamwEnd.meaning.quantity adamw.runs = some qw ∧
      f4RightSgdwEnd.meaning.quantity sgdw.runs = some qs ∧
      (1351 / 5000 : ℚ) ≤ qw - qs ∧ qw - qs ≤ 929 / 2000 ∧ qs < qw := by
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qw, qs, hqw, hqs, by linarith, by linarith, by linarith⟩

/-- ImageNet32x32 at 150 epochs: AdamWR minus SGDWR, Top-5 percentage points. -/
theorem imagenet_adamwr_minus_sgdwr (adamwr sgdwr : DesignatedRuns)
    (ha : ReportedHolds f4RightAdamwrEnd adamwr.runs)
    (hs : ReportedHolds f4RightSgdwrEnd sgdwr.runs) :
    ∃ qa qs : ℚ, f4RightAdamwrEnd.meaning.quantity adamwr.runs = some qa ∧
      f4RightSgdwrEnd.meaning.quantity sgdwr.runs = some qs ∧
      (253 / 10000 : ℚ) ≤ qa - qs ∧ qa - qs ≤ 531 / 2000 ∧ qs < qa := by
  obtain ⟨qa, hqa, al, au⟩ := holds_figure ha rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qa, qs, hqa, hqs, by linarith, by linarith, by linarith⟩

/-- ImageNet32x32 at 150 epochs: AdamWR minus AdamW, Top-5 percentage points. -/
theorem imagenet_adamwr_minus_adamw (adamwr adamw : DesignatedRuns)
    (hr : ReportedHolds f4RightAdamwrEnd adamwr.runs)
    (hw : ReportedHolds f4RightAdamwEnd adamw.runs) :
    ∃ qr qw : ℚ, f4RightAdamwrEnd.meaning.quantity adamwr.runs = some qr ∧
      f4RightAdamwEnd.meaning.quantity adamw.runs = some qw ∧
      (-319 / 625 : ℚ) ≤ qr - qw ∧ qr - qw ≤ -571 / 2000 ∧ qr < qw := by
  obtain ⟨qr, hqr, rl, ru⟩ := holds_figure hr rfl
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  exact ⟨qr, qw, hqr, hqw, by linarith, by linarith, by linarith⟩

/-- ImageNet32x32 at 150 epochs: SGDWR minus SGDW, Top-5 percentage points. -/
theorem imagenet_sgdwr_minus_sgdw (sgdwr sgdw : DesignatedRuns)
    (hr : ReportedHolds f4RightSgdwrEnd sgdwr.runs)
    (hw : ReportedHolds f4RightSgdwEnd sgdw.runs) :
    ∃ qr qw : ℚ, f4RightSgdwrEnd.meaning.quantity sgdwr.runs = some qr ∧
      f4RightSgdwEnd.meaning.quantity sgdw.runs = some qw ∧
      (-351 / 1250 : ℚ) ≤ qr - qw ∧ qr - qw ≤ -89 / 1250 ∧ qr < qw := by
  obtain ⟨qr, hqr, rl, ru⟩ := holds_figure hr rfl
  obtain ⟨qw, hqw, wl, wu⟩ := holds_figure hw rfl
  exact ⟨qr, qw, hqr, hqw, by linarith, by linarith, by linarith⟩

/-- ImageNet32x32 at 150 epochs: AdamWR minus SGDW. The interval spans zero;
no strict order or equality of the designated quantities is inferred. -/
theorem imagenet_adamwr_minus_sgdw (adamwr sgdw : DesignatedRuns)
    (ha : ReportedHolds f4RightAdamwrEnd adamwr.runs)
    (hs : ReportedHolds f4RightSgdwEnd sgdw.runs) :
    ∃ qa qs : ℚ, f4RightAdamwrEnd.meaning.quantity adamwr.runs = some qa ∧
      f4RightSgdwEnd.meaning.quantity sgdw.runs = some qs ∧
      (-143 / 1000 : ℚ) ≤ qa - qs ∧ qa - qs ≤ 409 / 5000 := by
  obtain ⟨qa, hqa, al, au⟩ := holds_figure ha rfl
  obtain ⟨qs, hqs, sl, su⟩ := holds_figure hs rfl
  exact ⟨qa, qs, hqa, hqs, by linarith, by linarith⟩

/-- Interval witnesses for AdamWR below SGDW, above SGDW, or equal at 15.5%.
These mathematical values are not historical runs and do not prove that any
particular designated experiment can realize them. -/
theorem imagenet_adamwr_sgdw_undetermined :
    orderStatus f4RightAdamwrEnd.reading f4RightSgdwEnd.reading = .undetermined ∧
    (∃ qa qs : ℚ, f4RightAdamwrEnd.reading.Admits qa ∧
      f4RightSgdwEnd.reading.Admits qs ∧ qa < qs) ∧
    (∃ qa qs : ℚ, f4RightAdamwrEnd.reading.Admits qa ∧
      f4RightSgdwEnd.reading.Admits qs ∧ qs < qa) ∧
    (∃ q : ℚ, f4RightAdamwrEnd.reading.Admits q ∧ f4RightSgdwEnd.reading.Admits q) := by
  refine ⟨by decide +kernel, ?_, ?_, ?_⟩
  · exact ⟨9646 / 625, 77883 / 5000, by decide +kernel,
      by decide +kernel, by norm_num⟩
  · exact ⟨155613 / 10000, 30959 / 2000, by decide +kernel,
      by decide +kernel, by norm_num⟩
  · exact ⟨31 / 2, by decide +kernel, by decide +kernel⟩

end AdamW.ReportedFigure4Comparisons
