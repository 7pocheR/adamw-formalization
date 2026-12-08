import AdamW.ExecutionReported

/-!
# Paper-reported observations and the conclusions they determine

Paper-reported values of Loshchilov and Hutter, *Decoupled Weight Decay
Regularization* (arXiv:1711.05101v3), entered as `ReportedObservation`s with
their exact location, measurement meaning and rational interval, and the finite
conclusions that these values determine.

Contour intervals are those of the reported-input table of the paper census
(schema adamw-reported-inputs/0.1, census version 0.4.4). Marker and curve-end
intervals use the conservative arithmetic reconstruction in
`adamw/evidence/reported-interval-bounds-20261025.json`: exact calibration,
marker-centre storage uncertainty, enclosure of the archived endpoint-rounding
preimages, and outward rounding to four decimal places. Every value is one
plotted value per hyperparameter setting of a figure panel, or a minimum over
plotted settings, read from the figure file as a justified interval; whether a plotted value is a single run or a mean over seeds is not
printed, so every meaning has the seed convention `unstated`. Minima over plotted
settings select on the test set itself. The paper does not list the test
examples, so the evaluation identity is the dataset and split name only.

Each conclusion below is a theorem whose only empirical hypotheses are the
`ReportedHolds` premises of the observations it uses, one designated run set per
figure panel: observations from the same panel refer to the same runs, values
from different panels to different runs. The conclusions are the census's
terminal quantitative readings: strict orders of the designated quantities
together with exact rational bounds on their differences and relative
improvements. They state nothing about the population of runs, the significance
of the differences, or the qualitative words of the paper.

The section on undetermined statements gives exactly what the readings determine
when they do not decide a statement: the interval of the difference, the order
status `undetermined`, and admitted values in both orders. For the printed
15 percent relative improvement it gives, for each candidate pair of compared
runs, the interval of the relative improvement and its relation to the printed
value, without choosing the pair and without correcting the printed value.
-/

namespace AdamW.Execution.Paper

open ExperimentComparisons ExperimentDesign

/-! ## Sources, reading procedures and shared meanings -/

/-- The pinned paper. -/
def paper : String := "arXiv:1711.05101v3, Loshchilov and Hutter, Decoupled Weight Decay Regularization"

/-- The TeX source of the pinned paper and the SHA-256 digest of its bytes. -/
def texFile : String := "iclr2019_crc.tex"

def texSha256 : String := "beddce2aac93739439a700998688cece0f79afcdb8888bbde7449b509f223319"

/-- Reading procedure for a node of a contour panel: the union of the colour
bands found within three pixels of the grid node (five if none), that is two
pixels plus one pixel for the measured uncertainty of the node position, widened
by one colour band on each side; an open end of the colour scale becomes 0 or
100 percent. It assumes
that the colour bar maps the interval between its printed end labels uniformly
onto its 64 bands (colour scale), that the plotted value at a node lies in the
band of the region at the node or in an adjacent band (rendering), and that the
grid nodes are the printed tick values, evenly spaced across the plotted surface
(grid positions). A minimum over plotted settings has the interval from the
smallest lower bound to the smallest upper bound of the nodes. -/
def contourReading : String :=
  "contour panel: colour bands within three pixels of the node (two pixels plus one for the node-position " ++
  "uncertainty; five if none) widened by one band on each side " ++
  "(reported-input table method M-CONTOUR-WIDE); assumptions: colour scale, rendering, grid positions"

/-- Reading procedure for a marker of a line plot: exact least-squares calibration
from saved tick rows and labels, with the maximum residual of both axes. The
saved centre admits an additional `0.005 + 2^-40` pixels for two-decimal storage
and binary64 rounding, besides the original three-pixel geometric uncertainty.
Take the hull with the archived endpoints widened by `0.00005 + 2^-40`, then
round the lower bound down and the upper bound up to four decimals. This encloses
the archived floating calculation without treating its calibration as exact.
It assumes the saved marker/tick identification, a calibrated linear axis, and
data points within the stated geometric uncertainty of the original centres. -/
def markerReading : String :=
  "line plot marker: exact tick calibration, maximum residual of both axes, three-pixel centre uncertainty " ++
  "plus 0.005 + 2^-40 pixels for centre storage; hull with archived endpoint rounding preimages " ++
  "(half-width 0.00005 + 2^-40), rounded outward to four decimals; assumptions: saved identifications, " ++
  "linear axis, marker geometry, binary64 means and nearest rounding; reported-interval-bounds-20261025.json"

/-- Reading procedure for the end value of a plotted curve at the right edge of
the plot box: exact two-point calibration, widened by the largest tick deviation
on the originally confirmed sides. The endpoint row lies in
`[max_row - M, min_row + M]`, assuming every selected pixel in the last K columns
is within M pixels vertically of it (CIFAR: K=2, M=3; ImageNet inset: K=7, M=7).
Take the hull with the archived endpoints widened by `0.00005 + 2^-40`, then
round outward to four decimals. Saved tick/pixel identification and the linear
axis through the box edges remain assumptions, not consequences of this arithmetic. -/
def curveEndReading : String :=
  "curve end: exact box-edge calibration and maximum tick deviation on confirmed sides; endpoint rows " ++
  "[max_row - M, min_row + M]; hull with archived endpoint rounding preimages " ++
  "(half-width 0.00005 + 2^-40), rounded outward to four decimals; assumptions: saved identifications, " ++
  "linear axis, every selected pixel within M vertical pixels of endpoint (CIFAR K=2 M=3; inset K=7 M=7), " ++
  "binary64 nearest rounding; reported-interval-bounds-20261025.json"

/-- The CIFAR-10 test split, identified by name only. -/
def cifar10Test : EvaluationIdentity := ⟨"CIFAR-10", "test", none⟩

/-- The ImageNet32x32 test split, identified by name only. -/
def imagenet32Test : EvaluationIdentity := ⟨"ImageNet32x32", "test", none⟩

/-- Initial learning rates of the Adam and AdamW panels of Figures 1 and 2: the
printed values 1, 1/2, ..., 1/1024 times 0.1. -/
def adamRates : List ℚ :=
  [1 / 10, 1 / 20, 1 / 40, 1 / 80, 1 / 160, 1 / 320, 1 / 640, 1 / 1280, 1 / 2560, 1 / 5120, 1 / 10240]

/-- Initial learning rates of the SGD and SGDW panels of Figure 2: the printed
values 1, 1/2, ..., 1/1024. -/
def sgdRates : List ℚ :=
  [1, 1 / 2, 1 / 4, 1 / 8, 1 / 16, 1 / 32, 1 / 64, 1 / 128, 1 / 256, 1 / 512, 1 / 1024]

/-- Decay coefficients of the Figure 1 panels: the printed values 0, 1/32, 1/16,
1/8, 1/4, 1/2, 1, 2 times 0.001. -/
def figure1Decays : List ℚ :=
  [0, 1 / 32000, 1 / 16000, 1 / 8000, 1 / 4000, 1 / 2000, 1 / 1000, 1 / 500]

/-- Decay coefficients of the Figure 2 panels: the printed values 0, 1/32, ...,
16 times 0.001. -/
def figure2Decays : List ℚ :=
  [0, 1 / 32000, 1 / 16000, 1 / 8000, 1 / 4000, 1 / 2000, 1 / 1000, 1 / 500, 1 / 250, 1 / 125, 2 / 125]

/-- The coupled convention of Adam and SGD with L2 regularization. -/
def coupled : Option (List CoefficientConvention) := some [.l2]

/-- The decoupled conventions, raw or normalized decay: the panels of AdamW and
SGDW whose axis does not say whether the weight decay is normalized admit both,
and never the coupled convention. -/
def decoupled : Option (List CoefficientConvention) := some [.rawDecay, .normalizedDecay]

/-- The meaning of a value of a Figure 1 or Figure 2 panel: Top-1 test error in
percent on CIFAR-10, the final eligible checkpoint at 100 epochs (Figure 1
caption, TeX line 438: "the final test error of a 26 2x64d ResNet on CIFAR-10
after 100 epochs"; Figure 2 caption, TeX line 515: "measured after 100 epochs"),
a 26 2x64d ResNet (depth 26, two residual branches, first block width 64), batch
size 128 (TeX line 469), the given method, admitted conventions, grid, schedule
and selected cells, one plotted value per setting with the seed convention not
stated. -/
def surface100 (method : Method) (conventions : Option (List CoefficientConvention))
    (rates decays : List ℚ) (schedule : SchedulePattern) (domain : CellDomain) :
    MeasurementMeaning where
  metric := .top1
  unit := .percent
  method := method
  conventions := conventions
  learningRates := .values rates
  decays := .values decays
  domain := domain
  plan := ⟨.epochs, some 100, some .finalEligible, none, none, some 100⟩
  conditions := ⟨some 26, some 2, some 64, none, some 128, none, none, none, none, some schedule⟩
  evaluation := cifar10Test
  seeds := .unstated

/-- A contour-panel observation. -/
def contourObservation (file sha256 item : String) (meaning : MeasurementMeaning) (lower upper : ℚ)
    (ordered : lower ≤ upper) : ReportedObservation :=
  ⟨⟨paper, file, sha256, item⟩, meaning, .figure lower upper ordered contourReading⟩

/-- The node domain of a learning rate and a decay coefficient. -/
def node (rate decay : ℚ) : CellDomain := .both (.rateEq rate) (.decayEq decay)

/-! ## Figure 1: three schedules, Adam with L2 regularization and AdamW -/

/-- RV-F1-ADAM-FIXED-MIN: Figure 1, top row, left column (Adam with L2
regularization, fixed learning rate): minimum over the 88 plotted settings. -/
def f1AdamFixedMin : ReportedObservation :=
  contourObservation "fig1_ADAMwithoutcosine.pdf"
    "51ed30e93156dea4676d9cd4613dca080bbfe7b4c2bdaf053ccddad77890557d"
    "Figure 1, top row, left column (Adam, fixed learning rate): minimum over the 88 plotted settings"
    (surface100 .adam coupled adamRates figure1Decays .fixed .all) (91 / 16) (47 / 8) (by norm_num)

/-- RV-F1-ADAM-STEP-MIN: Figure 1, top row, middle column (Adam with L2
regularization, step-drop schedule with drops at epochs 30, 60 and 80, TeX line
438): minimum over the 88 plotted settings. -/
def f1AdamStepMin : ReportedObservation :=
  contourObservation "suppfig2_ADAMwithstepdrop.pdf"
    "57fe53435ab52ff3e4f985070bb1971dbb64fb44b63be27d60b1254367ea529d"
    "Figure 1, top row, middle column (Adam, step-drop at epochs 30, 60 and 80): minimum over the 88 plotted settings"
    (surface100 .adam coupled adamRates figure1Decays (.stepDropAt [30, 60, 80]) .all)
    (87 / 16) (91 / 16) (by norm_num)

/-- RV-F1-ADAM-COSINE-MIN: Figure 1, top row, right column (Adam with L2
regularization, cosine annealing): minimum over the 88 plotted settings. -/
def f1AdamCosineMin : ReportedObservation :=
  contourObservation "fig1_ADAMwithcosine.pdf"
    "f08d296630ef6fc0e75dc8c98ca9672e92ffc335d0efc12734be9463a9a4e8fe"
    "Figure 1, top row, right column (Adam, cosine annealing): minimum over the 88 plotted settings"
    (surface100 .adam coupled adamRates figure1Decays .cosine .all) (19 / 4) 5 (by norm_num)

/-- RV-F1-ADAMW-FIXED-MIN: Figure 1, bottom row, left column (AdamW, fixed
learning rate): minimum over the 88 plotted settings. Whether the decay values
are raw or normalized is not printed for this figure, so both decoupled
conventions are admitted. -/
def f1AdamwFixedMin : ReportedObservation :=
  contourObservation "mADAMwithoutcosine.pdf"
    "0aa454e923c6e0d947ad3380b216fc573de9dc9ed4ee593f7cf6551174d818ff"
    "Figure 1, bottom row, left column (AdamW, fixed learning rate): minimum over the 88 plotted settings"
    (surface100 .adamw decoupled adamRates figure1Decays .fixed .all) (23 / 4) (95 / 16) (by norm_num)

/-- RV-F1-ADAMW-STEP-MIN: Figure 1, bottom row, middle column (AdamW, step-drop
schedule): minimum over the 88 plotted settings. -/
def f1AdamwStepMin : ReportedObservation :=
  contourObservation "mADAMstepdrop.pdf"
    "bdb2741912b8c58336daaa1ed5badd8ca47a637e97575e884dba9ca6b87becaf"
    "Figure 1, bottom row, middle column (AdamW, step-drop at epochs 30, 60 and 80): minimum over the 88 plotted settings"
    (surface100 .adamw decoupled adamRates figure1Decays (.stepDropAt [30, 60, 80]) .all)
    (75 / 16) (79 / 16) (by norm_num)

/-- RV-F1-ADAMW-COSINE-MIN: Figure 1, bottom row, right column (AdamW, cosine
annealing): minimum over the 88 plotted settings. -/
def f1AdamwCosineMin : ReportedObservation :=
  contourObservation "mADAMwithcosine.pdf"
    "43b2886b41a8868eef4aa26e5a221fc7edb3bea821830810e7efa50eb3ccf8ca"
    "Figure 1, bottom row, right column (AdamW, cosine annealing): minimum over the 88 plotted settings"
    (surface100 .adamw decoupled adamRates figure1Decays .cosine .all) (15 / 4) 4 (by norm_num)

/-- RV-F1-ADAM-FIXED-L2POS-MIN: Figure 1, top row, left column: minimum over the
77 plotted settings with a nonzero L2 factor. -/
def f1AdamFixedNonzeroMin : ReportedObservation :=
  contourObservation "fig1_ADAMwithoutcosine.pdf"
    "51ed30e93156dea4676d9cd4613dca080bbfe7b4c2bdaf053ccddad77890557d"
    "Figure 1, top row, left column (Adam, fixed learning rate): minimum over the 77 plotted settings with nonzero L2 factor"
    (surface100 .adam coupled adamRates figure1Decays .fixed (.decayNe 0)) (99 / 16) (51 / 8) (by norm_num)

/-- RV-F1-ADAMW-FIXED-L2POS-MIN: Figure 1, bottom row, left column: minimum over
the 77 plotted settings with a nonzero decay coefficient. -/
def f1AdamwFixedNonzeroMin : ReportedObservation :=
  contourObservation "mADAMwithoutcosine.pdf"
    "0aa454e923c6e0d947ad3380b216fc573de9dc9ed4ee593f7cf6551174d818ff"
    "Figure 1, bottom row, left column (AdamW, fixed learning rate): minimum over the 77 plotted settings with nonzero decay"
    (surface100 .adamw decoupled adamRates figure1Decays .fixed (.decayNe 0)) (49 / 8) (51 / 8) (by norm_num)

/-! ## Figure 2: coupling of learning rate and decay at 100 epochs -/

/-- Meaning of a value of the Figure 2 SGD panel. The schedule is the cosine
pattern by TeX line 506 ("we thus used cosine annealing for the remainder of the
experiments"). -/
def sgdSurface (domain : CellDomain) : MeasurementMeaning :=
  surface100 .sgd coupled sgdRates figure2Decays .cosine domain

def sgdwSurface (domain : CellDomain) : MeasurementMeaning :=
  surface100 .sgdw decoupled sgdRates figure2Decays .cosine domain

def adamSurface (domain : CellDomain) : MeasurementMeaning :=
  surface100 .adam coupled adamRates figure2Decays .cosine domain

def adamwSurface (domain : CellDomain) : MeasurementMeaning :=
  surface100 .adamw decoupled adamRates figure2Decays .cosine domain

def sgdFile : String := "fig2_SGD.pdf"
def sgdSha : String := "66dc7695f89d71897b29770c2b492dfc198202b301982000cbccd4d763f69f6b"
def sgdwFile : String := "mSGD.pdf"
def sgdwSha : String := "8bee190d390bb6bde867d5b892b3b798fd40f7b7b1a3a519251e0ced1cd91ea9"
def adamFile : String := "fig2_ADAM.pdf"
def adamSha : String := "e13a2a7e510d5801bc698ee2d703132d218e45f956c91c038175445a2321c5a2"
def adamwFile : String := "mADAM_widefig.pdf"
def adamwSha : String := "2d7d0ec840d80ed82c43958fbf87dff018daa02374407ad76687138c0eadabad"

/-- RV-F2-SGD-MIN: Figure 2, top left (SGD with momentum and L2
regularization): minimum over the 121 plotted settings. -/
def f2SgdMin : ReportedObservation :=
  contourObservation sgdFile sgdSha "Figure 2, top left (SGD): minimum over the 121 plotted settings"
    (sgdSurface .all) (15 / 4) (63 / 16) (by norm_num)

/-- RV-F2-SGD-BASE: Figure 2, top left: the plotted setting with learning rate
1/2 and L2 factor 1/8 times 0.001 (the top left black circle named at TeX line
534). -/
def f2SgdBase : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): plotted setting at learning rate 1/2, L2 factor 1/8 * 0.001"
    (sgdSurface (node (1 / 2) (1 / 8000))) (33 / 8) (69 / 16) (by norm_num)

/-- RV-F2-SGD-ROW-1/2: Figure 2, top left: minimum over the other ten plotted
settings with learning rate 1/2. -/
def f2SgdRowOthers : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): minimum over the other 10 plotted settings with learning rate 1/2"
    (sgdSurface (.both (.rateEq (1 / 2)) (.decayNe (1 / 8000)))) (35 / 8) (73 / 16) (by norm_num)

/-- RV-F2-SGD-COL-1/8: Figure 2, top left: minimum over the other ten plotted
settings with L2 factor 1/8 times 0.001. -/
def f2SgdColumnOthers : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): minimum over the other 10 plotted settings with L2 factor 1/8 * 0.001"
    (sgdSurface (.both (.decayEq (1 / 8000)) (.rateNe (1 / 2)))) (73 / 16) (19 / 4) (by norm_num)

/-- Figure 2, top left: the plotted setting with learning rate 1/8 and L2 factor
1/2 times 0.001, one of the three settings that the census determination of the
joint change lists as strictly better than the base setting (a node of the
panel readings of the reported-input table). -/
def f2SgdJointRate8 : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): plotted setting at learning rate 1/8, L2 factor 1/2 * 0.001"
    (sgdSurface (node (1 / 8) (1 / 2000))) (61 / 16) 4 (by norm_num)

/-- Figure 2, top left: the plotted setting with learning rate 1/16 and L2 factor
1 times 0.001 (the second listed setting; a panel node). -/
def f2SgdJointRate16 : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): plotted setting at learning rate 1/16, L2 factor 1 * 0.001"
    (sgdSurface (node (1 / 16) (1 / 1000))) (15 / 4) (63 / 16) (by norm_num)

/-- Figure 2, top left: the plotted setting with learning rate 1/32 and L2 factor
2 times 0.001 (the third listed setting; a panel node). -/
def f2SgdJointRate32 : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): plotted setting at learning rate 1/32, L2 factor 2 * 0.001"
    (sgdSurface (node (1 / 32) (1 / 500))) (31 / 8) (65 / 16) (by norm_num)

/-- RV-F2-SGD-L2POS-MIN: Figure 2, top left: minimum over the 110 plotted
settings with a nonzero L2 factor. -/
def f2SgdNonzeroMin : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): minimum over the 110 plotted settings with nonzero L2 factor"
    (sgdSurface (.decayNe 0)) (15 / 4) (63 / 16) (by norm_num)

/-- RV-F2-SGD-L2ZERO-MIN: Figure 2, top left: minimum over the 11 plotted
settings without L2 regularization. -/
def f2SgdZeroMin : ReportedObservation :=
  contourObservation sgdFile sgdSha
    "Figure 2, top left (SGD): minimum over the 11 plotted settings with L2 factor 0"
    (sgdSurface (.decayEq 0)) (23 / 4) (95 / 16) (by norm_num)

/-- RV-F2-SGDW-MIN: Figure 2, top right (SGDW): minimum over the 121 plotted
settings. -/
def f2SgdwMin : ReportedObservation :=
  contourObservation sgdwFile sgdwSha "Figure 2, top right (SGDW): minimum over the 121 plotted settings"
    (sgdwSurface .all) (15 / 4) 4 (by norm_num)

/-- A plotted setting of the Figure 2 SGDW panel on the row with learning rate
1/1024. -/
def f2SgdwSliceNode (printed : String) (decay lower upper : ℚ) (ordered : lower ≤ upper) :
    ReportedObservation :=
  contourObservation sgdwFile sgdwSha
    ("Figure 2, top right (SGDW): plotted setting at learning rate 1/1024, weight decay " ++ printed ++
      " * 0.001")
    (sgdwSurface (node (1 / 1024) decay)) lower upper ordered

/-- RV-F2-SGDW-SLICE-1/4: the setting with weight decay 1/4 times 0.001. -/
def f2SgdwSlice_1_4 : ReportedObservation := f2SgdwSliceNode "1/4" (1 / 4000) (93 / 16) 6 (by norm_num)

/-- The other ten settings of the row, from the panel readings of the
reported-input table (the census determination compares the setting above with
these ten intervals). -/
def f2SgdwSlice_0 : ReportedObservation := f2SgdwSliceNode "0" 0 (55 / 8) 100 (by norm_num)
def f2SgdwSlice_1_32 : ReportedObservation := f2SgdwSliceNode "1/32" (1 / 32000) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_1_16 : ReportedObservation := f2SgdwSliceNode "1/16" (1 / 16000) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_1_8 : ReportedObservation := f2SgdwSliceNode "1/8" (1 / 8000) (109 / 16) 100 (by norm_num)
def f2SgdwSlice_1_2 : ReportedObservation := f2SgdwSliceNode "1/2" (1 / 2000) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_1 : ReportedObservation := f2SgdwSliceNode "1" (1 / 1000) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_2 : ReportedObservation := f2SgdwSliceNode "2" (1 / 500) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_4 : ReportedObservation := f2SgdwSliceNode "4" (1 / 250) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_8 : ReportedObservation := f2SgdwSliceNode "8" (1 / 125) (55 / 8) 100 (by norm_num)
def f2SgdwSlice_16 : ReportedObservation := f2SgdwSliceNode "16" (2 / 125) (55 / 8) 100 (by norm_num)

/-- RV-F2-ADAM-MIN: Figure 2, bottom left (Adam with L2 regularization): minimum
over the 121 plotted settings. -/
def f2AdamMin : ReportedObservation :=
  contourObservation adamFile adamSha "Figure 2, bottom left (Adam): minimum over the 121 plotted settings"
    (adamSurface .all) (19 / 4) 5 (by norm_num)

/-- RV-F2-ADAM-L2POS-MIN: Figure 2, bottom left: minimum over the 110 plotted
settings with a nonzero L2 factor. -/
def f2AdamNonzeroMin : ReportedObservation :=
  contourObservation adamFile adamSha
    "Figure 2, bottom left (Adam): minimum over the 110 plotted settings with nonzero L2 factor"
    (adamSurface (.decayNe 0)) (19 / 4) 5 (by norm_num)

/-- RV-F2-ADAM-L2ZERO-MIN: Figure 2, bottom left: minimum over the 11 plotted
settings without L2 regularization. -/
def f2AdamZeroMin : ReportedObservation :=
  contourObservation adamFile adamSha
    "Figure 2, bottom left (Adam): minimum over the 11 plotted settings with L2 factor 0"
    (adamSurface (.decayEq 0)) (81 / 16) (21 / 4) (by norm_num)

/-- RV-F2-ADAMW-MIN: Figure 2, bottom right (AdamW): minimum over the 121
plotted settings. -/
def f2AdamwMin : ReportedObservation :=
  contourObservation adamwFile adamwSha "Figure 2, bottom right (AdamW): minimum over the 121 plotted settings"
    (adamwSurface .all) (15 / 4) 4 (by norm_num)

/-! ## Figure 3: 1800 epochs at learning rate 0.001 -/

/-- The meaning of a minimum over the plotted settings of Figure 3, bottom left:
test error in percent on CIFAR-10 (Top-1, as Section 4 reports for CIFAR-10), a
26 2x96d ResNet (TeX line 527), batch size 128, runs of 1800 epochs (TeX line
552), the initial learning rate 0.001 (TeX line 554), the given number of decay
settings (TeX line 555: "12 settings of the L2 regularization of Adam and 7
settings of the normalized weight decay of AdamW"), the cosine pattern by TeX
line 506. The epoch at which the plotted value is read is not printed, so the
endpoint rule and the endpoint budget are not declared. -/
def figure3Meaning (method : Method) (convention : CoefficientConvention) (settings : ℕ) :
    MeasurementMeaning where
  metric := .top1
  unit := .percent
  method := method
  conventions := some [convention]
  learningRates := .values [1 / 1000]
  decays := .count settings
  domain := .all
  plan := ⟨.epochs, some 1800, none, none, none, none⟩
  conditions := ⟨some 26, some 2, some 96, none, some 128, none, none, none, none, some .cosine⟩
  evaluation := cifar10Test
  seeds := .unstated

/-- RV-F3-BL-ADAM-MIN: Figure 3, bottom left, Adam series: minimum over its 12
plotted settings. -/
def f3AdamMin : ReportedObservation :=
  ⟨⟨paper, "Adam_AdamWR1_4.pdf", "08d673d3fc2c45d3c479adf9e795237217fd1a0291830149f262ed37b316b948",
      "Figure 3, bottom left, Adam series: minimum over the 12 plotted settings"⟩,
    figure3Meaning .adam .l2 12, .figure (35339 / 10000) (17781 / 5000) (by norm_num) markerReading⟩

/-- RV-F3-BL-ADAMW-MIN: Figure 3, bottom left, AdamW series: minimum over its 7
plotted settings. -/
def f3AdamwMin : ReportedObservation :=
  ⟨⟨paper, "Adam_AdamWR1_4.pdf", "08d673d3fc2c45d3c479adf9e795237217fd1a0291830149f262ed37b316b948",
      "Figure 3, bottom left, AdamW series: minimum over the 7 plotted settings"⟩,
    figure3Meaning .adamw .normalizedDecay 7, .figure (31097 / 10000) (783 / 250) (by norm_num)
      markerReading⟩

/-! ## Values for the printed 15 percent relative improvement -/

/-- The meaning of the end value of one plotted curve of Figure 4 (one plotted
setting per method, its values not printed), at the given epoch, in percent, with
batch size 128 and the cosine pattern by TeX line 506; the conventions are those
of the method's label (coupled for Adam, the two decoupled ones for AdamW). The
network, horizon and endpoint rule of these runs are not printed. -/
def curveEndMeaning (metric : ClassificationMetric) (method : Method)
    (conventions : Option (List CoefficientConvention)) (evaluation : EvaluationIdentity) (epoch : ℚ) :
    MeasurementMeaning where
  metric := metric
  unit := .percent
  method := method
  conventions := conventions
  learningRates := .count 1
  decays := .count 1
  domain := .all
  plan := ⟨.epochs, none, none, none, none, some epoch⟩
  conditions := ⟨none, none, none, none, some 128, none, none, none, none, some .cosine⟩
  evaluation := evaluation
  seeds := .unstated

def restartsFile : String := "restarts.pdf"
def restartsSha : String := "1b0860c1ca72fe0ffec0421150c16051e2b26817f486cc0d9409cd83ebec0444"
def restartsImageNetFile : String := "restartImageNet_zoom.pdf"
def restartsImageNetSha : String := "4206e2f3fd94633e4a86290d83f0cf72b09725d7437528bc913a269e0c4b07f5"

/-- RV-F4-L-END-ADAM: Figure 4, left (SuppFigure 5, top row), Adam curve: Top-1
test error on CIFAR-10 at its right end, epoch 1800. -/
def f4LeftAdamEnd : ReportedObservation :=
  ⟨⟨paper, restartsFile, restartsSha, "Figure 4, left, Adam curve (magenta, star markers): end value at epoch 1800"⟩,
    curveEndMeaning .top1 .adam coupled cifar10Test 1800,
    .figure (35449 / 10000) (35737 / 10000) (by norm_num) curveEndReading⟩

/-- RV-F4-L-END-ADAMW: Figure 4, left, AdamW curve, epoch 1800. -/
def f4LeftAdamwEnd : ReportedObservation :=
  ⟨⟨paper, restartsFile, restartsSha, "Figure 4, left, AdamW curve (blue, square markers): end value at epoch 1800"⟩,
    curveEndMeaning .top1 .adamw decoupled cifar10Test 1800,
    .figure (31109 / 10000) (31397 / 10000) (by norm_num) curveEndReading⟩

/-- RV-F4-R-END-ADAM: Figure 4, right, enlarged inset (SuppFigure 6, top row),
Adam curve: Top-5 test error on ImageNet32x32 at its right end, epoch 150. -/
def f4RightAdamEnd : ReportedObservation :=
  ⟨⟨paper, restartsImageNetFile, restartsImageNetSha,
      "Figure 4, right, enlarged inset, Adam curve (magenta, star markers): end value at epoch 150"⟩,
    curveEndMeaning .top5 .adam coupled imagenet32Test 150,
    .figure (17653 / 1000) (4449 / 250) (by norm_num) curveEndReading⟩

/-- RV-F4-R-END-ADAMW: Figure 4, right, enlarged inset, AdamW curve, epoch 150. -/
def f4RightAdamwEnd : ReportedObservation :=
  ⟨⟨paper, restartsImageNetFile, restartsImageNetSha,
      "Figure 4, right, enlarged inset, AdamW curve (blue, circle markers): end value at epoch 150"⟩,
    curveEndMeaning .top5 .adamw decoupled imagenet32Test 150,
    .figure (39617 / 2500) (1993 / 125) (by norm_num) curveEndReading⟩

/-- The meaning of a minimum over the plotted settings of SuppFigure 4, bottom
left: Top-5 test error in percent on ImageNet32x32 (caption, TeX line 1039), a
26 2x96d ResNet, batch size 128, the cosine pattern by TeX line 506, and the
given admitted conventions. The budget, the learning rate, the number of
settings and the epoch at which the value is read are not printed for
ImageNet32x32. -/
def supp4Meaning (method : Method) (conventions : Option (List CoefficientConvention)) :
    MeasurementMeaning where
  metric := .top5
  unit := .percent
  method := method
  conventions := conventions
  learningRates := .unstated
  decays := .unstated
  domain := .all
  plan := ⟨.epochs, none, none, none, none, none⟩
  conditions := ⟨some 26, some 2, some 96, none, some 128, none, none, none, none, some .cosine⟩
  evaluation := imagenet32Test
  seeds := .unstated

def supp4File : String := "ImageNetAdam_AdamWR1_5.pdf"
def supp4Sha : String := "497e155c8e1143d2d04db4fff34ad4fcb6ca772a7f3deafd8bcb695a9a43a170"

/-- RV-S4-BL-ADAM-MIN: SuppFigure 4, bottom left, Adam series: minimum over its
plotted settings. -/
def s4AdamMin : ReportedObservation :=
  ⟨⟨paper, supp4File, supp4Sha, "SuppFigure 4, bottom left, Adam series: minimum over the plotted settings"⟩,
    supp4Meaning .adam coupled, .figure (180701 / 10000) (181619 / 10000) (by norm_num) markerReading⟩

/-- RV-S4-BL-ADAMW-MIN: SuppFigure 4, bottom left, AdamW series: minimum over its
plotted settings. The axis label of the figure file reads "Normalized weight
decay times 10^-4 for AdamW", so the normalized convention is declared. -/
def s4AdamwMin : ReportedObservation :=
  ⟨⟨paper, supp4File, supp4Sha, "SuppFigure 4, bottom left, AdamW series: minimum over the plotted settings"⟩,
    supp4Meaning .adamw (some [.normalizedDecay]), .figure (159891 / 10000) (160809 / 10000) (by norm_num)
      markerReading⟩

/-- RV-TEX593-15 and RV-TEX182-15: the printed 15 percent relative improvement of
AdamW over Adam (TeX line 593: "AdamW achieved 15\% relative improvement in test
error compared to Adam both on CIFAR-10 ... and ImageNet32x32", at the default
learning rate 0.001; TeX line 182 cites Figures 2 and 3, both Top-1 test error on
CIFAR-10). The compared runs, endpoints and aggregation are not printed. Read
under an unknown rounding rule. -/
def printed15 : Reading := .printed 15 0 .withinOneUnit

/-- The same printed value read as rounded to the nearest percent. -/
def printed15Nearest : Reading := .printed 15 0 .nearest

def printed15Locations : List PaperLocation :=
  [⟨paper, texFile, texSha256,
      "TeX line 593: 'AdamW achieved 15\\% relative improvement in test error compared to Adam both on CIFAR-10'"⟩,
    ⟨paper, texFile, texSha256, "TeX line 182: 'achieving 15\\% relative improvement in test error'"⟩]

theorem printed15_interval :
    printed15.lower = 14 ∧ printed15.upper = 16 ∧ printed15Nearest.lower = 29 / 2 ∧
      printed15Nearest.upper = 31 / 2 := by
  norm_num [printed15, printed15Nearest, Reading.lower, Reading.upper, PrintedRounding.halfWidth]

/-! ## Interval lemmas -/

section Lemmas

variable {n classes k r d : ℕ} {unit : BudgetUnit} {s : EvaluationSet n classes}
  {design : Design unit k} {grid : ParameterGrid r d}

/-- The premise of a figure observation gives a quantity in the figure interval. -/
theorem holds_figure {obs : ReportedObservation} {runs : List (RunLabel × Experiment s design grid)}
    (h : ReportedHolds obs runs) {lo hi : ℚ} {ordered : lo ≤ hi} {j : String}
    (hr : obs.reading = .figure lo hi ordered j) : ∃ q, obs.meaning.quantity runs = some q ∧ lo ≤ q ∧ q ≤ hi := by
  obtain ⟨q, hq, h1, h2⟩ := h
  rw [hr] at h1 h2
  exact ⟨q, hq, h1, h2⟩

/-- A lower bound on a relative improvement. -/
theorem relative_ge {b c l : ℚ} (hb : 0 < b) (h : l * b ≤ b - c) : l ≤ relativeImprovement b c := by
  rw [relativeImprovement, le_div_iff₀ hb]
  exact h

/-- An upper bound on a relative improvement. -/
theorem relative_le {b c u : ℚ} (hb : 0 < b) (h : b - c ≤ u * b) : relativeImprovement b c ≤ u := by
  rw [relativeImprovement, div_le_iff₀ hb]
  exact h

/-- A minimum over a domain bounds the score of every selected cell from below. -/
theorem holds_lower_bound {obs : ReportedObservation} {runs : List (RunLabel × Experiment s design grid)}
    (h : ReportedHolds obs runs) {lo hi : ℚ} {ordered : lo ≤ hi} {j : String}
    (hr : obs.reading = .figure lo hi ordered j) {metric : ClassificationMetric} {u : ReportedUnit}
    (hm : obs.meaning.metric = metric) (hu : obs.meaning.unit = u)
    (he : design.plan.eligible.Nonempty) {c : Fin r × Fin d} (hc : c ∈ obs.meaning.domain.cells grid) :
    lo ≤ cellScore metric u runs he c := by
  obtain ⟨q, hq, h1, -⟩ := holds_figure h hr
  have := MeasurementMeaning.quantity_le_cellScore hq he hc
  rw [hm, hu] at this
  linarith

/-- A node observation bounds the score of the cell with its coordinate values. -/
theorem holds_node {obs : ReportedObservation} {runs : List (RunLabel × Experiment s design grid)}
    (h : ReportedHolds obs runs) {a x lo hi : ℚ} {ordered : lo ≤ hi} {j : String}
    (hD : obs.meaning.domain = .both (.rateEq a) (.decayEq x))
    (hr : obs.reading = .figure lo hi ordered j) {metric : ClassificationMetric} {u : ReportedUnit}
    (hm : obs.meaning.metric = metric) (hu : obs.meaning.unit = u)
    (he : design.plan.eligible.Nonempty) {c : Fin r × Fin d} (ha : grid.learningRate c.1 = a)
    (hx : grid.decay c.2 = x) : lo ≤ cellScore metric u runs he c ∧ cellScore metric u runs he c ≤ hi := by
  obtain ⟨q, hq, h1, h2⟩ := holds_figure h hr
  have hc : c ∈ obs.meaning.domain.cells grid := by
    rw [hD, CellDomain.mem_cells]
    simp [CellDomain.holds, ha, hx]
  have := MeasurementMeaning.quantity_node hD hq he hc
  rw [hm, hu] at this
  rw [this]
  exact ⟨h1, h2⟩

end Lemmas

/-- Membership in the declared decay coefficients of Figure 2. -/
theorem mem_figure2Decays {x : ℚ} (h : x ∈ figure2Decays) :
    x = 0 ∨ x = 1 / 32000 ∨ x = 1 / 16000 ∨ x = 1 / 8000 ∨ x = 1 / 4000 ∨ x = 1 / 2000 ∨
      x = 1 / 1000 ∨ x = 1 / 500 ∨ x = 1 / 250 ∨ x = 1 / 125 ∨ x = 2 / 125 := by
  simpa [figure2Decays] using h

/-! ## The conclusions the reported values determine -/

/-- STMT-F1-COSINE-BEST (TeX line 506, "cosine annealing clearly outperforms the
other learning rate schedules"), at its terminal quantitative reading: for Adam
and for AdamW the grid minimum with cosine annealing is below the grid minima with
the fixed and the step-drop schedule, with the differences, in percentage points,
in the stated intervals. -/
theorem figure1_cosine_best (adamFixed adamStep adamCosine adamwFixed adamwStep adamwCosine : DesignatedRuns)
    (h1 : ReportedHolds f1AdamFixedMin adamFixed.runs) (h2 : ReportedHolds f1AdamStepMin adamStep.runs)
    (h3 : ReportedHolds f1AdamCosineMin adamCosine.runs) (h4 : ReportedHolds f1AdamwFixedMin adamwFixed.runs)
    (h5 : ReportedHolds f1AdamwStepMin adamwStep.runs)
    (h6 : ReportedHolds f1AdamwCosineMin adamwCosine.runs) :
    ∃ af ast ac wf ws wc : ℚ,
      f1AdamFixedMin.meaning.quantity adamFixed.runs = some af ∧
      f1AdamStepMin.meaning.quantity adamStep.runs = some ast ∧
      f1AdamCosineMin.meaning.quantity adamCosine.runs = some ac ∧
      f1AdamwFixedMin.meaning.quantity adamwFixed.runs = some wf ∧
      f1AdamwStepMin.meaning.quantity adamwStep.runs = some ws ∧
      f1AdamwCosineMin.meaning.quantity adamwCosine.runs = some wc ∧
      ac < af ∧ ac < ast ∧ wc < wf ∧ wc < ws ∧
      -9 / 8 ≤ ac - af ∧ ac - af ≤ -11 / 16 ∧ -15 / 16 ≤ ac - ast ∧ ac - ast ≤ -7 / 16 ∧
      -35 / 16 ≤ wc - wf ∧ wc - wf ≤ -7 / 4 ∧ -19 / 16 ≤ wc - ws ∧ wc - ws ≤ -11 / 16 := by
  obtain ⟨af, haf, af1, af2⟩ := holds_figure h1 rfl
  obtain ⟨ast, has, as1, as2⟩ := holds_figure h2 rfl
  obtain ⟨ac, hac, ac1, ac2⟩ := holds_figure h3 rfl
  obtain ⟨wf, hwf, wf1, wf2⟩ := holds_figure h4 rfl
  obtain ⟨ws, hws, ws1, ws2⟩ := holds_figure h5 rfl
  obtain ⟨wc, hwc, wc1, wc2⟩ := holds_figure h6 rfl
  exact ⟨af, ast, ac, wf, ws, wc, haf, has, hac, hwf, hws, hwc, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- STMT-CONC-SCHEDULE-BENEFIT (TeX lines 178 to 179, "Adam can substantially
benefit from a scheduled learning rate multiplier"), at the census terminal
reading: the exact differences of STMT-F1-COSINE-BEST (for Adam and for AdamW,
the grid minimum with cosine annealing minus the grid minima with the fixed and
the step-drop schedule, all negative, in the stated intervals), together with the
finite counterpart in the reported-input table, the Adam grid minimum with cosine
annealing below the Adam grid minimum with a fixed learning rate: the difference
lies in `[11/16, 9/8]` percentage points and the relative improvement in
`[11/91, 9/47]`. -/
theorem schedule_benefit (adamFixed adamStep adamCosine adamwFixed adamwStep adamwCosine : DesignatedRuns)
    (h1 : ReportedHolds f1AdamFixedMin adamFixed.runs) (h2 : ReportedHolds f1AdamStepMin adamStep.runs)
    (h3 : ReportedHolds f1AdamCosineMin adamCosine.runs) (h4 : ReportedHolds f1AdamwFixedMin adamwFixed.runs)
    (h5 : ReportedHolds f1AdamwStepMin adamwStep.runs)
    (h6 : ReportedHolds f1AdamwCosineMin adamwCosine.runs) :
    ∃ af ast ac wf ws wc : ℚ,
      f1AdamFixedMin.meaning.quantity adamFixed.runs = some af ∧
      f1AdamStepMin.meaning.quantity adamStep.runs = some ast ∧
      f1AdamCosineMin.meaning.quantity adamCosine.runs = some ac ∧
      f1AdamwFixedMin.meaning.quantity adamwFixed.runs = some wf ∧
      f1AdamwStepMin.meaning.quantity adamwStep.runs = some ws ∧
      f1AdamwCosineMin.meaning.quantity adamwCosine.runs = some wc ∧
      ac < af ∧ ac < ast ∧ wc < wf ∧ wc < ws ∧
      -9 / 8 ≤ ac - af ∧ ac - af ≤ -11 / 16 ∧ -15 / 16 ≤ ac - ast ∧ ac - ast ≤ -7 / 16 ∧
      -35 / 16 ≤ wc - wf ∧ wc - wf ≤ -7 / 4 ∧ -19 / 16 ≤ wc - ws ∧ wc - ws ≤ -11 / 16 ∧
      11 / 16 ≤ af - ac ∧ af - ac ≤ 9 / 8 ∧
      11 / 91 ≤ relativeImprovement af ac ∧ relativeImprovement af ac ≤ 9 / 47 := by
  obtain ⟨af, ast, ac, wf, ws, wc, haf, hast, hac, hwf, hws, hwc, o1, o2, o3, o4, d1, d2, d3, d4, d5, d6, d7, d8⟩ :=
    figure1_cosine_best adamFixed adamStep adamCosine adamwFixed adamwStep adamwCosine h1 h2 h3 h4 h5 h6
  obtain ⟨af', haf', af1, af2⟩ := holds_figure h1 rfl
  obtain ⟨ac', hac', ac1, ac2⟩ := holds_figure h3 rfl
  have e1 : af' = af := Option.some.inj (haf'.symm.trans haf)
  have e2 : ac' = ac := Option.some.inj (hac'.symm.trans hac)
  rw [e1] at af1 af2
  rw [e2] at ac1 ac2
  exact ⟨af, ast, ac, wf, ws, wc, haf, hast, hac, hwf, hws, hwc, o1, o2, o3, o4, d1, d2, d3, d4, d5, d6, d7, d8,
    by linarith, by linarith, relative_ge (by linarith) (by linarith), relative_le (by linarith) (by linarith)⟩

/-- STMT-F2-SGD-COUPLING-WITNESS (TeX line 534), at its terminal reading, the
full-axis coordinate query at the printed base setting of the SGD panel (learning
rate 1/2, L2 factor 1/8 times 0.001): every other setting with the same learning
rate and every other setting with the same L2 factor has a larger score, and some
setting that changes both coordinates has a smaller score. All four observations
refer to the same runs. -/
theorem sgd_coupling_witness (sgd : DesignatedRuns) (hb : ReportedHolds f2SgdBase sgd.runs)
    (hr : ReportedHolds f2SgdRowOthers sgd.runs) (hc : ReportedHolds f2SgdColumnOthers sgd.runs)
    (hj : ReportedHolds f2SgdJointRate8 sgd.runs) :
    ∃ (he : sgd.design.plan.eligible.Nonempty) (base : ℚ),
      f2SgdBase.meaning.quantity sgd.runs = some base ∧
      (∀ c ∈ (CellDomain.both (.rateEq (1 / 2)) (.decayNe (1 / 8000))).cells sgd.grid,
        base < cellScore .top1 .percent sgd.runs he c) ∧
      (∀ c ∈ (CellDomain.both (.decayEq (1 / 8000)) (.rateNe (1 / 2))).cells sgd.grid,
        base < cellScore .top1 .percent sgd.runs he c) ∧
      ∃ c ∈ (CellDomain.both (.rateNe (1 / 2)) (.decayNe (1 / 8000))).cells sgd.grid,
        cellScore .top1 .percent sgd.runs he c < base := by
  obtain ⟨base, hbase, b1, b2⟩ := holds_figure hb rfl
  obtain ⟨he, -⟩ := MeasurementMeaning.quantity_attained hbase
  obtain ⟨qj, hqj, j1, j2⟩ := holds_figure hj rfl
  obtain ⟨he', cj, hcj, hscore⟩ := MeasurementMeaning.quantity_attained hqj
  refine ⟨he, base, hbase, ?_, ?_, ⟨cj, ?_, ?_⟩⟩
  · intro c hcm
    have := holds_lower_bound hr rfl (metric := .top1) (u := .percent) rfl rfl he hcm
    linarith
  · intro c hcm
    have := holds_lower_bound hc rfl (metric := .top1) (u := .percent) rfl rfl he hcm
    linarith
  · have hcj' : cj ∈ (node (1 / 8) (1 / 2000)).cells sgd.grid := hcj
    simp only [node, CellDomain.mem_cells, CellDomain.holds, Bool.and_eq_true,
      decide_eq_true_eq] at hcj' ⊢
    rw [hcj'.1, hcj'.2]
    norm_num
  · have : cellScore .top1 .percent sgd.runs he cj = qj := hscore
    linarith

/-- STMT-F2-SGD-COUPLING-WITNESS, the settings that change both coordinates and
that the census lists as strictly better (TeX line 534): the plotted settings
with learning rates 1/8, 1/16 and 1/32 and L2 factors 1/2, 1 and 2 times 0.001
each score below the base setting. All four observations refer to the same runs. -/
theorem sgd_coupling_witnesses (sgd : DesignatedRuns) (hb : ReportedHolds f2SgdBase sgd.runs)
    (h8 : ReportedHolds f2SgdJointRate8 sgd.runs) (h16 : ReportedHolds f2SgdJointRate16 sgd.runs)
    (h32 : ReportedHolds f2SgdJointRate32 sgd.runs) :
    ∃ base q8 q16 q32 : ℚ, f2SgdBase.meaning.quantity sgd.runs = some base ∧
      f2SgdJointRate8.meaning.quantity sgd.runs = some q8 ∧
      f2SgdJointRate16.meaning.quantity sgd.runs = some q16 ∧
      f2SgdJointRate32.meaning.quantity sgd.runs = some q32 ∧ q8 < base ∧ q16 < base ∧ q32 < base := by
  obtain ⟨base, hbase, b1, b2⟩ := holds_figure hb rfl
  obtain ⟨q8, hq8, a1, a2⟩ := holds_figure h8 rfl
  obtain ⟨q16, hq16, c1, c2⟩ := holds_figure h16 rfl
  obtain ⟨q32, hq32, e1, e2⟩ := holds_figure h32 rfl
  exact ⟨base, q8, q16, q32, hbase, hq8, hq16, hq32, by linarith, by linarith, by linarith⟩

/-- STMT-F2-SGDW-SLICE (TeX line 537, "leaving it fixed and only optimizing the
weight decay factor would yield a good value (of 1/4*0.001)"), at its terminal
reading: on the SGDW panel the setting with learning rate 1/1024 and weight decay
1/4 times 0.001 minimizes the score over the row with learning rate 1/1024, and
its excess over the grid minimum lies in `[29/16, 9/4]` percentage points. The
word "good" is not formalized; the excess is the quantity. All twelve
observations refer to the same runs. -/
theorem sgdw_slice (sgdw : DesignatedRuns) (h4000 : ReportedHolds f2SgdwSlice_1_4 sgdw.runs)
    (h0 : ReportedHolds f2SgdwSlice_0 sgdw.runs) (h32000 : ReportedHolds f2SgdwSlice_1_32 sgdw.runs)
    (h16000 : ReportedHolds f2SgdwSlice_1_16 sgdw.runs) (h8000 : ReportedHolds f2SgdwSlice_1_8 sgdw.runs)
    (h2000 : ReportedHolds f2SgdwSlice_1_2 sgdw.runs) (h1000 : ReportedHolds f2SgdwSlice_1 sgdw.runs)
    (h500 : ReportedHolds f2SgdwSlice_2 sgdw.runs) (h250 : ReportedHolds f2SgdwSlice_4 sgdw.runs)
    (h125 : ReportedHolds f2SgdwSlice_8 sgdw.runs) (h62 : ReportedHolds f2SgdwSlice_16 sgdw.runs)
    (hmin : ReportedHolds f2SgdwMin sgdw.runs) :
    ∃ (he : sgdw.design.plan.eligible.Nonempty) (v g : ℚ),
      f2SgdwSlice_1_4.meaning.quantity sgdw.runs = some v ∧
      f2SgdwMin.meaning.quantity sgdw.runs = some g ∧
      (∃ c ∈ (node (1 / 1024) (1 / 4000)).cells sgdw.grid,
        IsMinimizer ((CellDomain.rateEq (1 / 1024)).cells sgdw.grid) (cellScore .top1 .percent sgdw.runs he) c) ∧
      29 / 16 ≤ v - g ∧ v - g ≤ 9 / 4 := by
  obtain ⟨v, hv, v1, v2⟩ := holds_figure h4000 rfl
  obtain ⟨g, hg, g1, g2⟩ := holds_figure hmin rfl
  obtain ⟨he, c4, hc4, hs4⟩ := MeasurementMeaning.quantity_attained hv
  -- every decay coefficient of the grid is one of the declared values
  have hfit := (reportedHolds_accepts h4000).2.2.2.1
  have hdecay : ∀ c : Fin sgdw.rates × Fin sgdw.decays, sgdw.grid.decay c.2 ∈ figure2Decays := fun c =>
    hfit.2.1 _ (by simp)
  refine ⟨he, v, g, hv, hg, ⟨c4, hc4, ?_⟩, by linarith, by linarith⟩
  have hs4' : cellScore .top1 .percent sgdw.runs he c4 = v := hs4
  refine ⟨?_, fun c hc => ?_⟩
  · have hc4' : c4 ∈ (node (1 / 1024) (1 / 4000)).cells sgdw.grid := hc4
    simp only [node, CellDomain.mem_cells, CellDomain.holds, Bool.and_eq_true,
      decide_eq_true_eq] at hc4' ⊢
    exact hc4'.1
  · rw [CellDomain.mem_cells] at hc
    simp only [CellDomain.holds, decide_eq_true_eq] at hc
    rw [hs4']
    rcases mem_figure2Decays (hdecay c) with hx | hx | hx | hx | hx | hx | hx | hx | hx | hx | hx
    · linarith [(holds_node h0 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h32000 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h16000 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h8000 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · have hcn : c ∈ f2SgdwSlice_1_4.meaning.domain.cells sgdw.grid := by
        show c ∈ (node (1 / 1024) (1 / 4000)).cells sgdw.grid
        simp only [node, CellDomain.mem_cells, CellDomain.holds, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hc, hx⟩
      exact le_of_eq (MeasurementMeaning.quantity_node (μ := f2SgdwSlice_1_4.meaning) rfl hv he hcn).symm
    · linarith [(holds_node h2000 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h1000 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h500 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h250 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h125 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]
    · linarith [(holds_node h62 rfl rfl (metric := .top1) (u := .percent) rfl rfl he hc hx).1]

/-- STMT-F2-ADAM-ABOVE-SGD (TeX line 540, "Adam's best hyperparameter settings
performed clearly worse than SGD's best ones"), at its terminal reading: the SGD
grid minimum is below the Adam grid minimum, and the difference lies in
`[13/16, 5/4]` percentage points. The two grids differ: the Adam learning rates
are the SGD ones times 0.1. -/
theorem adam_above_sgd (sgd adam : DesignatedRuns) (hs : ReportedHolds f2SgdMin sgd.runs)
    (ha : ReportedHolds f2AdamMin adam.runs) :
    ∃ qs qa : ℚ, f2SgdMin.meaning.quantity sgd.runs = some qs ∧
      f2AdamMin.meaning.quantity adam.runs = some qa ∧ qs < qa ∧
      13 / 16 ≤ qa - qs ∧ qa - qs ≤ 5 / 4 := by
  obtain ⟨qs, hqs, s1, s2⟩ := holds_figure hs rfl
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  exact ⟨qs, qa, hqs, hqa, by linarith, by linarith, by linarith⟩

/-- STMT-F2-SGD-L2-BENEFIT (TeX line 540, the SGD counterpart of "Adam did not
benefit from it at all"), at its terminal reading: on the SGD panel the minimum
over the settings with a nonzero L2 factor is below the minimum over the settings
without L2 regularization, by `[29/16, 35/16]` percentage points; and the benefit
of L2 regularization, the minimum without it minus the minimum with it, is
smaller for Adam than for SGD, by `[21/16, 17/8]` percentage points. -/
theorem sgd_l2_benefit (sgd adam : DesignatedRuns) (hsp : ReportedHolds f2SgdNonzeroMin sgd.runs)
    (hsz : ReportedHolds f2SgdZeroMin sgd.runs) (hap : ReportedHolds f2AdamNonzeroMin adam.runs)
    (haz : ReportedHolds f2AdamZeroMin adam.runs) :
    ∃ sp sz ap az : ℚ, f2SgdNonzeroMin.meaning.quantity sgd.runs = some sp ∧
      f2SgdZeroMin.meaning.quantity sgd.runs = some sz ∧
      f2AdamNonzeroMin.meaning.quantity adam.runs = some ap ∧
      f2AdamZeroMin.meaning.quantity adam.runs = some az ∧
      sp < sz ∧ 29 / 16 ≤ sz - sp ∧ sz - sp ≤ 35 / 16 ∧
      az - ap < sz - sp ∧ 21 / 16 ≤ (sz - sp) - (az - ap) ∧ (sz - sp) - (az - ap) ≤ 17 / 8 := by
  obtain ⟨sp, hsp', sp1, sp2⟩ := holds_figure hsp rfl
  obtain ⟨sz, hsz', sz1, sz2⟩ := holds_figure hsz rfl
  obtain ⟨ap, hap', ap1, ap2⟩ := holds_figure hap rfl
  obtain ⟨az, haz', az1, az2⟩ := holds_figure haz rfl
  exact ⟨sp, sz, ap, az, hsp', hsz', hap', haz', by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- STMT-F2-ADAMW-BELOW-ADAM (TeX line 543, "The results for the best
hyperparameter settings were substantially better than the best ones of Adam with
L2 regularization"), at its terminal reading: the AdamW grid minimum is below the
Adam grid minimum; the difference lies in `[-5/4, -3/4]` percentage points and the
relative improvement in `[3/19, 1/4]`. -/
theorem adamw_below_adam (adam adamw : DesignatedRuns) (ha : ReportedHolds f2AdamMin adam.runs)
    (hw : ReportedHolds f2AdamwMin adamw.runs) :
    ∃ qa qw : ℚ, f2AdamMin.meaning.quantity adam.runs = some qa ∧
      f2AdamwMin.meaning.quantity adamw.runs = some qw ∧ qw < qa ∧
      -5 / 4 ≤ qw - qa ∧ qw - qa ≤ -3 / 4 ∧
      3 / 19 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 1 / 4 := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  exact ⟨qa, qw, hqa, hqw, by linarith, by linarith, by linarith,
    relative_ge (by linarith) (by linarith), relative_le (by linarith) (by linarith)⟩

/-- STMT-F3-L2-NOT-AS-GOOD (TeX line 557, "the use of L2 weight decay in Adam did
not yield as good results as decoupled weight decay in AdamW"), at its terminal
reading: the minimum over the 7 plotted AdamW settings of Figure 3, bottom left,
is below the minimum over the 12 plotted Adam settings; the difference lies in
`[4019/10000, 893/2000]` percentage points and the relative improvement in
`[4019/35339, 4465/35562]`. Both observations refer to the same panel but to
different runs (different methods). -/
theorem figure3_l2_not_as_good (adam adamw : DesignatedRuns) (ha : ReportedHolds f3AdamMin adam.runs)
    (hw : ReportedHolds f3AdamwMin adamw.runs) :
    ∃ qa qw : ℚ, f3AdamMin.meaning.quantity adam.runs = some qa ∧
      f3AdamwMin.meaning.quantity adamw.runs = some qw ∧ qw < qa ∧
      4019 / 10000 ≤ qa - qw ∧ qa - qw ≤ 893 / 2000 ∧
      4019 / 35339 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 4465 / 35562 := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  exact ⟨qa, qw, hqa, hqw, by linarith, by linarith, by linarith,
    relative_ge (by linarith) (by linarith), relative_le (by linarith) (by linarith)⟩

/-- The decoupled panel meanings reject the coupled convention label: runs that
contain an experiment labelled with the L2 convention have no quantity for the
AdamW and SGDW panels of Figures 1 and 2 and the AdamW curve ends of Figure 4, so
their reported-observation premises fail for such runs. -/
theorem decoupled_rejects_coupled_label {n classes k r d : ℕ} {unit : BudgetUnit}
    {s : EvaluationSet n classes} {design : Design unit k} {grid : ParameterGrid r d}
    (runs : List (RunLabel × Experiment s design grid)) {p : RunLabel × Experiment s design grid} (hp : p ∈ runs)
    (hl : p.2.coefficientConvention = .l2) :
    f1AdamwFixedMin.meaning.quantity runs = none ∧ f1AdamwStepMin.meaning.quantity runs = none ∧
      f1AdamwCosineMin.meaning.quantity runs = none ∧ f2AdamwMin.meaning.quantity runs = none ∧
      f2SgdwMin.meaning.quantity runs = none ∧ f2SgdwSlice_1_4.meaning.quantity runs = none ∧
      f4LeftAdamwEnd.meaning.quantity runs = none ∧ f4RightAdamwEnd.meaning.quantity runs = none := by
  have hn : ∀ μ : MeasurementMeaning, μ.conventions = decoupled → μ.quantity runs = none := by
    intro μ hμ
    refine MeasurementMeaning.quantity_eq_none_of_run hp fun hf => ?_
    have h2 : p.2.coefficientConvention ∈ [CoefficientConvention.rawDecay, .normalizedDecay] := hf.2 _ hμ
    rw [hl] at h2
    simp at h2
  exact ⟨hn _ rfl, hn _ rfl, hn _ rfl, hn _ rfl, hn _ rfl, hn _ rfl, hn _ rfl, hn _ rfl⟩

/-! ## Statements the reported values do not determine -/

/-- STMT-F1-ADAMW-BELOW-ADAM, fixed learning rate: the readings of the two grid
minima overlap, so they determine neither strict order. Both strict orders occur
among admitted values. -/
theorem figure1_fixed_undetermined :
    orderStatus f1AdamwFixedMin.reading f1AdamFixedMin.reading = .undetermined ∧
      (∃ qw qa, f1AdamwFixedMin.reading.Admits qw ∧ f1AdamFixedMin.reading.Admits qa ∧ qw < qa) ∧
      (∃ qw qa, f1AdamwFixedMin.reading.Admits qw ∧ f1AdamFixedMin.reading.Admits qa ∧ qa < qw) := by
  refine ⟨?_, ⟨23 / 4, 47 / 8, ?_, ?_, by norm_num⟩, ⟨95 / 16, 91 / 16, ?_, ?_, by norm_num⟩⟩ <;>
    norm_num [orderStatus, f1AdamwFixedMin, f1AdamFixedMin, contourObservation, Reading.Admits,
      Reading.lower, Reading.upper]

/-- STMT-F1-ADAMW-BELOW-ADAM, fixed learning rate, as a quantity: with the
premises, the AdamW minus Adam difference of the grid minima lies in
`[-1/8, 1/4]` percentage points, an interval that contains zero. -/
theorem figure1_fixed_difference (adamFixed adamwFixed : DesignatedRuns)
    (ha : ReportedHolds f1AdamFixedMin adamFixed.runs) (hw : ReportedHolds f1AdamwFixedMin adamwFixed.runs) :
    ∃ qa qw : ℚ, f1AdamFixedMin.meaning.quantity adamFixed.runs = some qa ∧
      f1AdamwFixedMin.meaning.quantity adamwFixed.runs = some qw ∧ -1 / 8 ≤ qw - qa ∧ qw - qa ≤ 1 / 4 := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  exact ⟨qa, qw, hqa, hqw, by linarith, by linarith⟩

/-- STMT-F1-ADAMW-BELOW-ADAM, step-drop and cosine schedules: the parts that the
readings determine. AdamW is below Adam with differences in `[-1, -1/2]` and
`[-5/4, -3/4]` percentage points. -/
theorem figure1_annealed_parts (adamStep adamCosine adamwStep adamwCosine : DesignatedRuns)
    (h1 : ReportedHolds f1AdamStepMin adamStep.runs) (h2 : ReportedHolds f1AdamCosineMin adamCosine.runs)
    (h3 : ReportedHolds f1AdamwStepMin adamwStep.runs) (h4 : ReportedHolds f1AdamwCosineMin adamwCosine.runs) :
    ∃ ast ac ws wc : ℚ, f1AdamStepMin.meaning.quantity adamStep.runs = some ast ∧
      f1AdamCosineMin.meaning.quantity adamCosine.runs = some ac ∧
      f1AdamwStepMin.meaning.quantity adamwStep.runs = some ws ∧
      f1AdamwCosineMin.meaning.quantity adamwCosine.runs = some wc ∧
      ws < ast ∧ wc < ac ∧ -1 ≤ ws - ast ∧ ws - ast ≤ -1 / 2 ∧ -5 / 4 ≤ wc - ac ∧ wc - ac ≤ -3 / 4 := by
  obtain ⟨ast, has, as1, as2⟩ := holds_figure h1 rfl
  obtain ⟨ac, hac, ac1, ac2⟩ := holds_figure h2 rfl
  obtain ⟨ws, hws, ws1, ws2⟩ := holds_figure h3 rfl
  obtain ⟨wc, hwc, wc1, wc2⟩ := holds_figure h4 rfl
  exact ⟨ast, ac, ws, wc, has, hac, hws, hwc, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith⟩

/-- STMT-F1-ADAMW-BELOW-ADAM, fixed learning rate, restricted to nonzero decay
(not the census reading): the AdamW minus Adam difference of the minima over the
settings with a nonzero coefficient lies in `[-1/4, 3/16]` percentage points, and
the readings determine neither order. -/
theorem figure1_fixed_nonzero_undetermined (adamFixed adamwFixed : DesignatedRuns)
    (ha : ReportedHolds f1AdamFixedNonzeroMin adamFixed.runs)
    (hw : ReportedHolds f1AdamwFixedNonzeroMin adamwFixed.runs) :
    (∃ qa qw : ℚ, f1AdamFixedNonzeroMin.meaning.quantity adamFixed.runs = some qa ∧
      f1AdamwFixedNonzeroMin.meaning.quantity adamwFixed.runs = some qw ∧
      -1 / 4 ≤ qw - qa ∧ qw - qa ≤ 3 / 16) ∧
    orderStatus f1AdamwFixedNonzeroMin.reading f1AdamFixedNonzeroMin.reading = .undetermined := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  refine ⟨⟨qa, qw, hqa, hqw, by linarith, by linarith⟩, ?_⟩
  norm_num [orderStatus, f1AdamwFixedNonzeroMin, f1AdamFixedNonzeroMin, contourObservation,
    Reading.lower, Reading.upper]

/-- STMT-R15-RELATIVE, candidate pair Figure 4 left (CIFAR-10, Top-1, curve ends
at epoch 1800): the relative improvement lies in `[4052/35449, 356/2749]`, below
14 percent, so it is outside the printed 15 percent under any rounding rule. -/
theorem r15_figure4_left (adam adamw : DesignatedRuns) (ha : ReportedHolds f4LeftAdamEnd adam.runs)
    (hw : ReportedHolds f4LeftAdamwEnd adamw.runs) :
    ∃ qa qw : ℚ, f4LeftAdamEnd.meaning.quantity adam.runs = some qa ∧
      f4LeftAdamwEnd.meaning.quantity adamw.runs = some qw ∧
      4052 / 35449 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 356 / 2749 ∧
      ¬ printed15.Admits (100 * relativeImprovement qa qw) := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  have hlo := relative_ge (c := qw) (l := 4052 / 35449) (show 0 < qa by linarith) (by linarith)
  have hhi := relative_le (c := qw) (u := 356 / 2749) (show 0 < qa by linarith) (by linarith)
  refine ⟨qa, qw, hqa, hqw, hlo, hhi, fun h => ?_⟩
  have h1 := h.1
  rw [printed15_interval.1] at h1
  linarith

/-- STMT-R15-RELATIVE, candidate pair Figure 4 right inset (ImageNet32x32, Top-5,
curve ends at epoch 150): the relative improvement lies in
`[1709/17653, 4873/44490]`, below 14 percent. -/
theorem r15_figure4_right (adam adamw : DesignatedRuns) (ha : ReportedHolds f4RightAdamEnd adam.runs)
    (hw : ReportedHolds f4RightAdamwEnd adamw.runs) :
    ∃ qa qw : ℚ, f4RightAdamEnd.meaning.quantity adam.runs = some qa ∧
      f4RightAdamwEnd.meaning.quantity adamw.runs = some qw ∧
      1709 / 17653 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 4873 / 44490 ∧
      ¬ printed15.Admits (100 * relativeImprovement qa qw) := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  have hlo := relative_ge (c := qw) (l := 1709 / 17653) (show 0 < qa by linarith) (by linarith)
  have hhi := relative_le (c := qw) (u := 4873 / 44490) (show 0 < qa by linarith) (by linarith)
  refine ⟨qa, qw, hqa, hqw, hlo, hhi, fun h => ?_⟩
  have h1 := h.1
  rw [printed15_interval.1] at h1
  linarith

/-- STMT-R15-RELATIVE, candidate pair Figure 3 bottom left (minima over the
plotted settings, CIFAR-10): the relative improvement lies in
`[4019/35339, 4465/35562]`, below 14 percent. -/
theorem r15_figure3 (adam adamw : DesignatedRuns) (ha : ReportedHolds f3AdamMin adam.runs)
    (hw : ReportedHolds f3AdamwMin adamw.runs) :
    ∃ qa qw : ℚ, f3AdamMin.meaning.quantity adam.runs = some qa ∧
      f3AdamwMin.meaning.quantity adamw.runs = some qw ∧
      4019 / 35339 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 4465 / 35562 ∧
      ¬ printed15.Admits (100 * relativeImprovement qa qw) := by
  obtain ⟨qa, qw, hqa, hqw, -, -, -, hlo, hhi⟩ := figure3_l2_not_as_good adam adamw ha hw
  refine ⟨qa, qw, hqa, hqw, hlo, hhi, fun h => ?_⟩
  have h1 := h.1
  rw [printed15_interval.1] at h1
  linarith

/-- STMT-R15-RELATIVE, candidate pair SuppFigure 4 bottom left (minima over the
plotted settings, ImageNet32x32, Top-5): the relative improvement lies in
`[19892/180701, 21728/181619]`, below 14 percent. -/
theorem r15_supp4 (adam adamw : DesignatedRuns) (ha : ReportedHolds s4AdamMin adam.runs)
    (hw : ReportedHolds s4AdamwMin adamw.runs) :
    ∃ qa qw : ℚ, s4AdamMin.meaning.quantity adam.runs = some qa ∧
      s4AdamwMin.meaning.quantity adamw.runs = some qw ∧
      19892 / 180701 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 21728 / 181619 ∧
      ¬ printed15.Admits (100 * relativeImprovement qa qw) := by
  obtain ⟨qa, hqa, a1, a2⟩ := holds_figure ha rfl
  obtain ⟨qw, hqw, w1, w2⟩ := holds_figure hw rfl
  have hlo := relative_ge (c := qw) (l := 19892 / 180701) (show 0 < qa by linarith) (by linarith)
  have hhi := relative_le (c := qw) (u := 21728 / 181619) (show 0 < qa by linarith) (by linarith)
  refine ⟨qa, qw, hqa, hqw, hlo, hhi, fun h => ?_⟩
  have h1 := h.1
  rw [printed15_interval.1] at h1
  linarith

/-- STMT-R15-RELATIVE, candidate pair Figure 2 bottom row (grid minima, CIFAR-10,
100 epochs; cited by TeX line 182): the relative improvement lies in
`[3/19, 1/4]`. Read as rounded to the nearest percent, the printed 15 percent
admits no value of this interval. -/
theorem r15_figure2 (adam adamw : DesignatedRuns) (ha : ReportedHolds f2AdamMin adam.runs)
    (hw : ReportedHolds f2AdamwMin adamw.runs) :
    ∃ qa qw : ℚ, f2AdamMin.meaning.quantity adam.runs = some qa ∧
      f2AdamwMin.meaning.quantity adamw.runs = some qw ∧
      3 / 19 ≤ relativeImprovement qa qw ∧ relativeImprovement qa qw ≤ 1 / 4 ∧
      ¬ printed15Nearest.Admits (100 * relativeImprovement qa qw) := by
  obtain ⟨qa, qw, hqa, hqw, -, -, -, hlo, hhi⟩ := adamw_below_adam adam adamw ha hw
  refine ⟨qa, qw, hqa, hqw, hlo, hhi, fun h => ?_⟩
  have h2 := h.2
  rw [printed15_interval.2.2.2] at h2
  linarith

/-- STMT-R15-RELATIVE, candidate pair Figure 2 bottom row, under an unknown
rounding rule: the readings determine neither consistency nor inconsistency with
the printed 15 percent. Admitted grid minima give a relative improvement inside
`[14, 16]` percent, and others give one outside. -/
theorem r15_figure2_undetermined :
    (∃ qa qw, f2AdamMin.reading.Admits qa ∧ f2AdamwMin.reading.Admits qw ∧
      printed15.Admits (100 * relativeImprovement qa qw)) ∧
    (∃ qa qw, f2AdamMin.reading.Admits qa ∧ f2AdamwMin.reading.Admits qw ∧
      ¬ printed15.Admits (100 * relativeImprovement qa qw)) := by
  refine ⟨⟨19 / 4, 4, ?_, ?_, ?_⟩, ⟨5, 15 / 4, ?_, ?_, ?_⟩⟩ <;>
    norm_num [f2AdamMin, f2AdamwMin, contourObservation, Reading.Admits, Reading.lower, Reading.upper,
      printed15, relativeImprovement, PrintedRounding.halfWidth]

end AdamW.Execution.Paper
