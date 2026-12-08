import AdamW.PaperSurfaces.S3Cifar

/-!
# SuppFigure 3, rows 3 and 4: AdamW and SGDW on ImageNet32x32 after 1, 16 and 64 epochs

The six ImageNet32x32 panels of the figure with TeX label `sfig_2` (TeX lines
1014 to 1031): third row AdamW (`sfig2_ADAMWR_1.pdf`, `sfig2_ADAMWR_16.pdf`,
`sfig2_ADAMWR_64.pdf`), fourth row SGDW (`sfig2_SGDWR_1.pdf`, `sfig2_SGDWR_16.pdf`,
`sfig2_SGDWR_64.pdf`), columns 1, 16 and 64 epochs. These are panels S3-I1-ADAMW,
S3-I16-ADAMW, S3-I64-ADAMW, S3-I1-SGDW, S3-I16-SGDW and S3-I64-SGDW of the pinned
reported-input table, each a 6-by-7 grid of 42 nodes, 252 in all.

Per node the module keeps the widened bounds (node entries 4 and 5) and the
printed circle flag (entry 6). A missing upper bound is the percentage bound 100,
not a colour-bar maximum. Nodes are kept in the table's row-major order:
learning-rate index `a` follows the vertical axis, decay index `d` the
horizontal axis. These are conditional observations, not authenticated or
replicated results. The circle flags are reported marker data. The caption of
this figure does not say what the circles mean (TeX line 534 states the top-10
convention only for Figure 2), so no ranking is assumed.

Coordinates are the actual axis values:

* AdamW learning rates: printed 1/2, ..., 1/64 times the axis multiplier 0.01.
* SGDW learning rates: printed 1/2, ..., 1/64, multiplier 1.
* Normalized weight decay of all six panels: 0, 1/160, 1/80, 1/40, 1/20, 1/10,
  1/5, multiplier 1.

Learning-rate indices of the two optimizers therefore refer to different values,
and no index is identified across the two axes.

Sources of the meaning fields (`panelMeaning`):

* metric Top-5 in percent, final value: caption line 1029 ("We show the final
  test Top-1 error on CIFAR-10 (...) and Top-5 error on ImageNet32x32 (last two
  rows for AdamW and SGDW, both with normalized weight decay)").
* method AdamW (third row) or SGDW (fourth row), normalized convention: the same
  caption. The file names say ADAMWR and SGDWR. Restarted execution is not
  inferred from file names; the method labels follow the caption.
* endpoint budget 1, 16 or 64 epochs with the final eligible endpoint: caption
  ("after different numbers of epochs (see columns)") and the panel titles. The
  total run horizon is left undeclared. The caption does not print it separately,
  and the file names together with the footnote at TeX line 881 ("T is the total
  number of epochs in the current restart") leave its identification with the
  column epoch count unresolved.
* network 26 2x64d: line 1029.
* batch size 128: TeX line 469 ("We always used a batch size of 128"). The
  sentence precedes the introduction of ImageNet32x32 in the same paragraph.
  Applying it to these runs reads "always" as global, a disclosed association.
* schedule cosine: the panel entries record no schedule (`schedule: null`). The
  pattern is inherited from the global statement at TeX line 506, a disclosed
  association assumption. `SchedulePattern.cosine` does not fix the periods, so
  it neither asserts nor excludes restarts.
* evaluation: `imagenet32Test`, the ImageNet32x32 test split by name only.
* seeds `.unstated`: one run, or the arithmetic mean over runs with distinct
  seeds, as the existing quantity computes it; which of the two is not printed.
* training-set size, evaluation crops and shake flags are left undeclared.
-/

namespace AdamW.Execution.Paper.Surfaces.S3ImageNet

open AdamW.Execution.Paper.Surfaces.S3Cifar (widened)

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

/-- The epoch counts of the three columns: 1, 16 and 64 epochs. -/
def budget : Fin 3 → ℚ := ![1, 16, 64]

/-- AdamW initial learning rates: the printed values 1/2, ..., 1/64 times the axis
multiplier 0.01. -/
def adamwLearningRate : Fin 6 → ℚ :=
  ![(1 / 200), (1 / 400), (1 / 800), (1 / 1600), (1 / 3200), (1 / 6400)]

/-- SGDW initial learning rates: the printed values 1/2, ..., 1/64, axis
multiplier 1. -/
def sgdwLearningRate : Fin 6 → ℚ := ![(1 / 2), (1 / 4), (1 / 8), (1 / 16), (1 / 32), (1 / 64)]

/-- Normalized weight decay of all six panels, axis multiplier 1. -/
def decay : Fin 7 → ℚ := ![0, (1 / 160), (1 / 80), (1 / 40), (1 / 20), (1 / 10), (1 / 5)]

def adamwPanelId : Fin 3 → String := !["S3-I1-ADAMW", "S3-I16-ADAMW", "S3-I64-ADAMW"]

def sgdwPanelId : Fin 3 → String := !["S3-I1-SGDW", "S3-I16-SGDW", "S3-I64-SGDW"]

def adamwFile : Fin 3 → String :=
  !["sfig2_ADAMWR_1.pdf", "sfig2_ADAMWR_16.pdf", "sfig2_ADAMWR_64.pdf"]

def adamwSha256 : Fin 3 → String :=
  !["fc0d44b4af403c6cf1902f8c3e3d36691d3bc4c458257b85cf79eb31979a156f",
    "a0da6d05826093aba88a7586757843eb0a8822903239555682c8a0b361293f39",
    "c952a54895b6955d1f83cafaf2657c1b401526f8088e0428a5e86b0c9ac07ece"]

def sgdwFile : Fin 3 → String := !["sfig2_SGDWR_1.pdf", "sfig2_SGDWR_16.pdf", "sfig2_SGDWR_64.pdf"]

def sgdwSha256 : Fin 3 → String :=
  !["972616ce14603eb6724e85d32d3e27ce1ddb237fea67d8161b73acdb51ae3419",
    "f38fd918900ab47c0846b687884bb6dc373365964b0d0ac60e620fd788a536c0",
    "6a45ee835ced2e383937f9b8107c377ecd53eadfd4895c85d9724d0300fb64f5"]

/-- The meaning of a value of an ImageNet32x32 panel with the given method,
declared learning rates and column, over the given cells. The fields and their
sources are listed in the module comment; the run horizon is left open. -/
def panelMeaning (method : AdamW.ExperimentDesign.Method) (rates : List ℚ) (t : Fin 3)
    (domain : CellDomain) : MeasurementMeaning where
  metric := .top5
  unit := .percent
  method := method
  conventions := some [.normalizedDecay]
  learningRates := .values rates
  decays := .values (List.ofFn decay)
  domain := domain
  plan := ⟨.epochs, none, some .finalEligible, none, none, some (budget t)⟩
  conditions := ⟨some 26, some 2, some 64, none, some 128, none, none, none, none, some .cosine⟩
  evaluation := imagenet32Test
  seeds := .unstated

/-- Third row: AdamW. -/
def adamwMeaning (t : Fin 3) (domain : CellDomain) : MeasurementMeaning :=
  panelMeaning .adamw (List.ofFn adamwLearningRate) t domain

/-- Fourth row: SGDW. -/
def sgdwMeaning (t : Fin 3) (domain : CellDomain) : MeasurementMeaning :=
  panelMeaning .sgdw (List.ofFn sgdwLearningRate) t domain

/-- S3-I1-ADAMW (colour bar 40 to 100, band width 15/16). -/
def adamw1Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (1045 / 16) (545 / 8) (by norm_num), widened (125 / 2) (1045 / 16) (by norm_num),
      widened (485 / 8) (515 / 8) (by norm_num), widened (235 / 4) (985 / 16) (by norm_num),
      widened (235 / 4) (985 / 16) (by norm_num), widened (485 / 8) (515 / 8) (by norm_num),
      widened (1135 / 16) (295 / 4) (by norm_num)],
    ![widened (985 / 16) (515 / 8) (by norm_num), widened (955 / 16) (125 / 2) (by norm_num),
      widened (955 / 16) (125 / 2) (by norm_num), widened (925 / 16) (985 / 16) (by norm_num),
      widened (455 / 8) (955 / 16) (by norm_num), widened (485 / 8) (1015 / 16) (by norm_num),
      widened (1135 / 16) (295 / 4) (by norm_num)],
    ![widened (985 / 16) (515 / 8) (by norm_num), widened (985 / 16) (515 / 8) (by norm_num),
      widened (485 / 8) (1015 / 16) (by norm_num), widened (485 / 8) (1015 / 16) (by norm_num),
      widened (485 / 8) (1015 / 16) (by norm_num), widened (515 / 8) (545 / 8) (by norm_num),
      widened (1195 / 16) (155 / 2) (by norm_num)],
    ![widened (515 / 8) (1075 / 16) (by norm_num), widened (515 / 8) (1075 / 16) (by norm_num),
      widened (515 / 8) (1075 / 16) (by norm_num), widened (1045 / 16) (545 / 8) (by norm_num),
      widened (265 / 4) (1105 / 16) (by norm_num), widened (575 / 8) (1195 / 16) (by norm_num),
      widened (1315 / 16) 85 (by norm_num)],
    ![widened (545 / 8) (1135 / 16) (by norm_num), widened (1105 / 16) (575 / 8) (by norm_num),
      widened (545 / 8) (575 / 8) (by norm_num), widened 70 (1165 / 16) (by norm_num),
      widened (575 / 8) (1195 / 16) (by norm_num), widened (1285 / 16) (665 / 8) (by norm_num),
      widened (725 / 8) (1495 / 16) (by norm_num)],
    ![widened (1195 / 16) (155 / 2) (by norm_num), widened (1195 / 16) (155 / 2) (by norm_num),
      widened (1195 / 16) (155 / 2) (by norm_num), widened (605 / 8) (1255 / 16) (by norm_num),
      widened (635 / 8) (665 / 8) (by norm_num), widened (355 / 4) (1465 / 16) (by norm_num),
      widened (755 / 8) (1555 / 16) (by norm_num)]]

/-- S3-I16-ADAMW (colour bar 20 to 30, band width 5/32). -/
def adamw16Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (475 / 16) 100 (by norm_num), widened (855 / 32) (875 / 32) (by norm_num),
      widened (785 / 32) 25 (by norm_num), widened (755 / 32) (385 / 16) (by norm_num),
      widened (755 / 32) (385 / 16) (by norm_num), widened (855 / 32) (875 / 32) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (895 / 32) (455 / 16) (by norm_num), widened (785 / 32) (805 / 32) (by norm_num),
      widened (755 / 32) (385 / 16) (by norm_num), widened (725 / 32) (185 / 8) (by norm_num),
      widened (735 / 32) (375 / 16) (by norm_num), widened (815 / 32) (835 / 32) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (425 / 16) (865 / 32) (by norm_num), widened (775 / 32) (395 / 16) (by norm_num),
      widened (185 / 8) (755 / 32) (by norm_num), widened (725 / 32) (185 / 8) (by norm_num),
      widened (375 / 16) (765 / 32) (by norm_num), widened (855 / 32) (435 / 16) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (845 / 32) (215 / 8) (by norm_num), widened (195 / 8) (795 / 32) (by norm_num),
      widened (375 / 16) (765 / 32) (by norm_num), widened (755 / 32) (385 / 16) (by norm_num),
      widened (795 / 32) (815 / 32) (by norm_num), widened (455 / 16) (465 / 16) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (875 / 32) (445 / 16) (by norm_num), widened (815 / 32) (835 / 32) (by norm_num),
      widened 25 (815 / 32) (by norm_num), widened (405 / 16) (415 / 16) (by norm_num),
      widened (55 / 2) (225 / 8) (by norm_num), widened (475 / 16) 100 (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (475 / 16) 100 (by norm_num), widened (455 / 16) (925 / 32) (by norm_num),
      widened (885 / 32) (225 / 8) (by norm_num), widened (455 / 16) (925 / 32) (by norm_num),
      widened (475 / 16) 100 (by norm_num), widened (475 / 16) 100 (by norm_num),
      widened (475 / 16) 100 (by norm_num)]]

/-- S3-I64-ADAMW (colour bar 17 to 23, band width 3/32). -/
def adamw64Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (365 / 16) 100 (by norm_num), widened (353 / 16) (715 / 32) (by norm_num),
      widened (329 / 16) (667 / 32) (by norm_num), widened (625 / 32) (317 / 16) (by norm_num),
      widened (625 / 32) (317 / 16) (by norm_num), widened (655 / 32) (83 / 4) (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (365 / 16) 100 (by norm_num), widened (335 / 16) (341 / 16) (by norm_num),
      widened (157 / 8) 20 (by norm_num), widened (601 / 32) (305 / 16) (by norm_num),
      widened (299 / 16) (607 / 32) (by norm_num), widened (631 / 32) 20 (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (365 / 16) 100 (by norm_num), widened (323 / 16) (329 / 16) (by norm_num),
      widened (613 / 32) (311 / 16) (by norm_num), widened (595 / 32) (151 / 8) (by norm_num),
      widened (595 / 32) (151 / 8) (by norm_num), widened (323 / 16) (655 / 32) (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (721 / 32) (365 / 16) (by norm_num), widened (157 / 8) 20 (by norm_num),
      widened (151 / 8) (613 / 32) (by norm_num), widened (151 / 8) (613 / 32) (by norm_num),
      widened (625 / 32) (317 / 16) (by norm_num), widened (685 / 32) (697 / 32) (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (353 / 16) (715 / 32) (by norm_num), widened (317 / 16) (323 / 16) (by norm_num),
      widened (619 / 32) (157 / 8) (by norm_num), widened (157 / 8) 20 (by norm_num),
      widened (667 / 32) (169 / 8) (by norm_num), widened (365 / 16) 100 (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (721 / 32) (365 / 16) (by norm_num), widened (655 / 32) (667 / 32) (by norm_num),
      widened 20 (649 / 32) (by norm_num), widened (673 / 32) (341 / 16) (by norm_num),
      widened (365 / 16) 100 (by norm_num), widened (365 / 16) 100 (by norm_num),
      widened (365 / 16) 100 (by norm_num)]]

/-- S3-I1-SGDW (colour bar 40 to 100, band width 15/16). -/
def sgdw1Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (235 / 4) (985 / 16) (by norm_num), widened (455 / 8) (955 / 16) (by norm_num),
      widened (895 / 16) (235 / 4) (by norm_num), widened (425 / 8) (895 / 16) (by norm_num),
      widened (425 / 8) (895 / 16) (by norm_num), widened (865 / 16) (455 / 8) (by norm_num),
      widened (125 / 2) (1045 / 16) (by norm_num)],
    ![widened (925 / 16) (485 / 8) (by norm_num), widened (895 / 16) (235 / 4) (by norm_num),
      widened (895 / 16) (235 / 4) (by norm_num), widened (425 / 8) (895 / 16) (by norm_num),
      widened (425 / 8) (895 / 16) (by norm_num), widened (895 / 16) (955 / 16) (by norm_num),
      widened (1045 / 16) (545 / 8) (by norm_num)],
    ![widened (955 / 16) (125 / 2) (by norm_num), widened (925 / 16) (485 / 8) (by norm_num),
      widened (925 / 16) (485 / 8) (by norm_num), widened (895 / 16) (235 / 4) (by norm_num),
      widened 55 (925 / 16) (by norm_num), widened (955 / 16) (125 / 2) (by norm_num),
      widened 70 (1165 / 16) (by norm_num)],
    ![widened (1015 / 16) (265 / 4) (by norm_num), widened (985 / 16) (515 / 8) (by norm_num),
      widened (485 / 8) (515 / 8) (by norm_num), widened (955 / 16) (125 / 2) (by norm_num),
      widened (485 / 8) (1015 / 16) (by norm_num), widened (1015 / 16) (1075 / 16) (by norm_num),
      widened (1195 / 16) (155 / 2) (by norm_num)],
    ![widened (265 / 4) 70 (by norm_num), widened (265 / 4) (1105 / 16) (by norm_num),
      widened (1045 / 16) (545 / 8) (by norm_num), widened (515 / 8) (545 / 8) (by norm_num),
      widened (1045 / 16) (545 / 8) (by norm_num), widened (575 / 8) (605 / 8) (by norm_num),
      widened (1375 / 16) (355 / 4) (by norm_num)],
    ![widened (575 / 8) (1195 / 16) (by norm_num), widened (1135 / 16) (295 / 4) (by norm_num),
      widened (1135 / 16) (295 / 4) (by norm_num), widened (575 / 8) (1195 / 16) (by norm_num),
      widened (295 / 4) (1225 / 16) (by norm_num), widened (665 / 8) (695 / 8) (by norm_num),
      widened (1525 / 16) (785 / 8) (by norm_num)]]

/-- S3-I16-SGDW (colour bar 20 to 30, band width 5/32). -/
def sgdw16Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (885 / 32) (225 / 8) (by norm_num), widened (795 / 32) (815 / 32) (by norm_num),
      widened (95 / 4) (775 / 32) (by norm_num), widened (45 / 2) (735 / 32) (by norm_num),
      widened (725 / 32) (185 / 8) (by norm_num), widened (375 / 16) (765 / 32) (by norm_num),
      widened (215 / 8) (875 / 32) (by norm_num)],
    ![widened (845 / 32) (215 / 8) (by norm_num), widened (95 / 4) (195 / 8) (by norm_num),
      widened (365 / 16) (375 / 16) (by norm_num), widened (355 / 16) (725 / 32) (by norm_num),
      widened (45 / 2) (735 / 32) (by norm_num), widened (755 / 32) (385 / 16) (by norm_num),
      widened (435 / 16) (885 / 32) (by norm_num)],
    ![widened (825 / 32) (105 / 4) (by norm_num), widened (95 / 4) (775 / 32) (by norm_num),
      widened (725 / 32) (185 / 8) (by norm_num), widened (355 / 16) (725 / 32) (by norm_num),
      widened (715 / 32) (365 / 16) (by norm_num), widened (765 / 32) (195 / 8) (by norm_num),
      widened (225 / 8) (915 / 32) (by norm_num)],
    ![widened (415 / 16) (845 / 32) (by norm_num), widened (95 / 4) (775 / 32) (by norm_num),
      widened (725 / 32) (185 / 8) (by norm_num), widened (45 / 2) (735 / 32) (by norm_num),
      widened (745 / 32) (95 / 4) (by norm_num), widened 25 (205 / 8) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (865 / 32) (55 / 2) (by norm_num), widened (385 / 16) (395 / 16) (by norm_num),
      widened (745 / 32) (765 / 32) (by norm_num), widened (185 / 8) (95 / 4) (by norm_num),
      widened (195 / 8) (795 / 32) (by norm_num), widened (855 / 32) (875 / 32) (by norm_num),
      widened (475 / 16) 100 (by norm_num)],
    ![widened (925 / 32) (235 / 8) (by norm_num), widened (205 / 8) (835 / 32) (by norm_num),
      widened (785 / 32) 25 (by norm_num), widened (395 / 16) (805 / 32) (by norm_num),
      widened (105 / 4) (855 / 32) (by norm_num), widened (475 / 16) 100 (by norm_num),
      widened (475 / 16) 100 (by norm_num)]]

/-- S3-I64-SGDW (colour bar 17 to 23, band width 3/32). -/
def sgdw64Readings : Fin 6 → Fin 7 → Reading :=
  ![![widened (365 / 16) 100 (by norm_num), widened (169 / 8) (685 / 32) (by norm_num),
      widened 20 (163 / 8) (by norm_num), widened (619 / 32) (157 / 8) (by norm_num),
      widened (613 / 32) (311 / 16) (by norm_num), widened (613 / 32) (625 / 32) (by norm_num),
      widened (655 / 32) (83 / 4) (by norm_num)],
    ![widened (365 / 16) 100 (by norm_num), widened (661 / 32) (335 / 16) (by norm_num),
      widened (157 / 8) (637 / 32) (by norm_num), widened (151 / 8) (613 / 32) (by norm_num),
      widened (299 / 16) (607 / 32) (by norm_num), widened (613 / 32) (625 / 32) (by norm_num),
      widened (655 / 32) (83 / 4) (by norm_num)],
    ![widened (359 / 16) (727 / 32) (by norm_num), widened (643 / 32) (163 / 8) (by norm_num),
      widened (77 / 4) (625 / 32) (by norm_num), widened (299 / 16) (607 / 32) (by norm_num),
      widened (37 / 2) (151 / 8) (by norm_num), widened (613 / 32) (625 / 32) (by norm_num),
      widened (667 / 32) (169 / 8) (by norm_num)],
    ![widened (709 / 32) (359 / 16) (by norm_num), widened (157 / 8) 20 (by norm_num),
      widened (151 / 8) (77 / 4) (by norm_num), widened (595 / 32) (151 / 8) (by norm_num),
      widened (299 / 16) (607 / 32) (by norm_num), widened (157 / 8) (637 / 32) (by norm_num),
      widened (691 / 32) (175 / 8) (by norm_num)],
    ![widened (703 / 32) (89 / 4) (by norm_num), widened (619 / 32) (631 / 32) (by norm_num),
      widened (607 / 32) (77 / 4) (by norm_num), widened (37 / 2) (601 / 32) (by norm_num),
      widened (613 / 32) (625 / 32) (by norm_num), widened (661 / 32) (335 / 16) (by norm_num),
      widened (365 / 16) 100 (by norm_num)],
    ![widened (359 / 16) (727 / 32) (by norm_num), widened (157 / 8) 20 (by norm_num),
      widened (151 / 8) (613 / 32) (by norm_num), widened (305 / 16) (619 / 32) (by norm_num),
      widened (323 / 16) (329 / 16) (by norm_num), widened (89 / 4) (721 / 32) (by norm_num),
      widened (365 / 16) 100 (by norm_num)]]

/-- The AdamW tables by column (1, 16, 64 epochs). -/
def adamwReadings : Fin 3 → Fin 6 → Fin 7 → Reading :=
  ![adamw1Readings, adamw16Readings, adamw64Readings]

/-- The SGDW tables by column (1, 16, 64 epochs). -/
def sgdwReadings : Fin 3 → Fin 6 → Fin 7 → Reading :=
  ![sgdw1Readings, sgdw16Readings, sgdw64Readings]

/-- Printed circle flags of the AdamW panels (node entry 6), in the row and column
order of `adamwReadings`. Reported marker data; no ranking is assumed. -/
def adamwCircled : Fin 3 → Fin 6 → Fin 7 → Bool :=
  ![![![false, false, false, true, true, false, false],
      ![false, true, true, true, true, true, false],
      ![false, false, true, true, true, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false]],
    ![![false, false, false, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, false, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false]],
    ![![false, false, false, false, true, false, false],
      ![false, false, false, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, false, false, false, false],
      ![false, false, false, false, false, false, false]]]

/-- Printed circle flags of the SGDW panels (node entry 6), in the row and column
order of `sgdwReadings`. Reported marker data; no ranking is assumed. -/
def sgdwCircled : Fin 3 → Fin 6 → Fin 7 → Bool :=
  ![![![false, false, true, true, true, true, false],
      ![false, true, true, true, true, false, false],
      ![false, false, false, true, true, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false]],
    ![![false, false, false, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, false, false, false],
      ![false, false, false, false, false, false, false],
      ![false, false, false, false, false, false, false]],
    ![![false, false, false, false, false, false, false],
      ![false, false, false, true, true, false, false],
      ![false, false, false, true, true, false, false],
      ![false, false, true, true, true, false, false],
      ![false, false, true, true, false, false, false],
      ![false, false, true, false, false, false, false]]]

/-- The AdamW node observations by column. -/
def adamwObservation (t : Fin 3) (a : Fin 6) (d : Fin 7) : ReportedObservation where
  location := ⟨paper, adamwFile t, adamwSha256 t,
    s!"{adamwPanelId t}: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := adamwMeaning t (node (adamwLearningRate a) (decay d))
  reading := adamwReadings t a d

/-- The SGDW node observations by column. -/
def sgdwObservation (t : Fin 3) (a : Fin 6) (d : Fin 7) : ReportedObservation where
  location := ⟨paper, sgdwFile t, sgdwSha256 t,
    s!"{sgdwPanelId t}: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := sgdwMeaning t (node (sgdwLearningRate a) (decay d))
  reading := sgdwReadings t a d

end AdamW.Execution.Paper.Surfaces.S3ImageNet
