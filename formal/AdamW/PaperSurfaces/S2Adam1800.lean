import AdamW.ExecutionPaperInputs

/-!
# SuppFigure 2: standard Adam after 1800 epochs, complete widened node readings

All sixteen nodes of the single panel `Adam1800withoutcosine.pdf` (TeX label
`baseline1800`, figure at TeX lines 1003 to 1007), panel S2-ADAM-1800 of the
pinned reported-input table, with the widened bounds (node entries 4 and 5); a
missing upper bound is the percentage bound 100, not the colour-bar maximum 5.
These are conditional observations, not authenticated or replicated results.
The contour reading assumptions and the unstated seed aggregation remain
explicit premises.

Coordinates are the actual axis values. Both printed axes have multiplier 1.
Index `a` follows the vertical axis in the table's order (initial learning
rates 1e-2, 1e-3, 1e-4, 1e-5) and index `d` the horizontal axis (L2
regularization factors 1e-6, 1e-5, 1e-4, 1e-3).

Sources of the meaning fields (`panelMeaning`):

* method Adam with the coupled L2 convention and a fixed learning rate: TeX line
  982 ("standard Adam" (Adam with L$_2$ regularization and a fixed learning
  rate)) and the caption, line 1006. The global cosine statement of TeX line
  506 does not apply: the fixed rate of standard Adam is the stated exception.
* horizon 1800 epochs, final value: line 1006 ("the final test error ... after
  1800 epochs") and line 982 ("much longer runs (1800 epochs)").
* network 26 2x96d (depth 26, two residual branches, first block width 96):
  line 1006, with the naming convention of line 472.
* batch size 128: line 469 ("We always used a batch size of 128").
* evaluation: the CIFAR-10 test split, by name only (line 1006).
* metric Top-1 in percent: the caption prints "final test error" without naming
  the metric. Top-1 is declared by the paper's CIFAR-10 usage: every CIFAR-10
  error whose metric is named is Top-1 (lines 515, 577, 1029) and Top-5 is
  reported for ImageNet32x32 only. This is the same dataset-association reading
  as for the Figure 1 meaning `surface100` (caption, line 438, likewise without
  "Top-1"); it is an external interpretation assumption, not a proved fact.
* seeds unstated: whether a plotted value is one run or a mean is not printed.
* training-set size, evaluation crops and shake flags are not printed for this
  figure and are left undeclared.

The meaning differs from `surface100` in budget, network width and schedule, so
`surface100` is not reused here.
-/

namespace AdamW.Execution.Paper.Surfaces.S2Adam1800

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def figureFile : String := "Adam1800withoutcosine.pdf"

def figureSha256 : String := "7600c0e4503e383b75ae277e7b76d5947285a79a8dfac18cbfb7ec0c65f46337"

/-- Initial learning rates, vertical axis, multiplier 1: 1e-2, 1e-3, 1e-4, 1e-5. -/
def learningRate : Fin 4 → ℚ := ![(1 / 100), (1 / 1000), (1 / 10000), (1 / 100000)]

/-- L2 regularization factors, horizontal axis, multiplier 1: 1e-6, 1e-5, 1e-4,
1e-3. -/
def decay : Fin 4 → ℚ := ![(1 / 1000000), (1 / 100000), (1 / 10000), (1 / 1000)]

/-- The meaning of a value of the panel over the given cells: Top-1 test error in
percent on CIFAR-10 (dataset-association reading, see the module comment), the
final eligible checkpoint at 1800 epochs, standard Adam with the coupled L2
convention, a 26 2x96d ResNet, batch size 128, a fixed learning rate, the panel's
complete coordinate sets, one plotted value per setting with the seed convention
not stated. -/
def panelMeaning (domain : CellDomain) : MeasurementMeaning where
  metric := .top1
  unit := .percent
  method := .adam
  conventions := coupled
  learningRates := .values (List.ofFn learningRate)
  decays := .values (List.ofFn decay)
  domain := domain
  plan := ⟨.epochs, some 1800, some .finalEligible, none, none, some 1800⟩
  conditions := ⟨some 26, some 2, some 96, none, some 128, none, none, none, none, some .fixed⟩
  evaluation := cifar10Test
  seeds := .unstated

def readings : Fin 4 → Fin 4 → Reading :=
  ![![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (143 / 32) (147 / 32) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (39 / 8) (159 / 32) (by norm_num) contourReading, .figure (145 / 32) (37 / 8) (by norm_num) contourReading, .figure (141 / 32) (9 / 2) (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading],
    ![.figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading, .figure (79 / 16) 100 (by norm_num) contourReading]]

def observation (a : Fin 4) (d : Fin 4) : ReportedObservation where
  location := ⟨paper, figureFile, figureSha256,
    s!"S2-ADAM-1800: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := panelMeaning (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.S2Adam1800
