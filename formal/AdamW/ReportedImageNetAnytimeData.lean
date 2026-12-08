import AdamW.ExperimentComparisons

/-!
Explicit rational projection of `imagenet-anytime-display-20261027.json`.
The companion Python script reproduces this whole file and checks exact text
correspondence. It is not a kernel-verified importer. The following finite
arithmetic facts are proved from all retained entries, not supplied as premises.
-/

namespace AdamW.ReportedImageNetAnytime.Data

/-- Index zero is completed epoch 1. `none` is an absent lower row bound,
not an absent observation; the first three observations are upper-clipped. -/
def baselineLower : Fin 65 → Option ℚ :=
  ![none,
    none,
    none,
    some (8),
    some (60),
    some (60),
    some (136),
    some (155),
    some (171),
    some (197),
    some (194),
    some (180),
    some (186),
    some (230),
    some (233),
    some (238),
    some (246),
    some (252),
    some (260),
    some (262),
    some (260),
    some (260),
    some (278),
    some (282),
    some (286),
    some (275),
    some (274),
    some (284),
    some (283),
    some (298),
    some (283),
    some (284),
    some (288),
    some (317),
    some (316),
    some (320),
    some (324),
    some (322),
    some (323),
    some (333),
    some (331),
    some (340),
    some (334),
    some (335),
    some (338),
    some (338),
    some (345),
    some (349),
    some (352),
    some (356),
    some (361),
    some (350),
    some (367),
    some (363),
    some (369),
    some (380),
    some (379),
    some (379),
    some (381),
    some (386),
    some (384),
    some (383),
    some (392),
    some (396),
    some (400)]

def baselineUpper : Fin 65 → ℚ :=
  ![12,
    12,
    12,
    68,
    170,
    170,
    169,
    216,
    218,
    203,
    211,
    235,
    248,
    250,
    252,
    262,
    265,
    269,
    275,
    278,
    300,
    300,
    297,
    308,
    309,
    304,
    307,
    320,
    313,
    304,
    326,
    330,
    331,
    330,
    333,
    338,
    340,
    338,
    339,
    343,
    351,
    353,
    352,
    356,
    354,
    358,
    362,
    367,
    369,
    372,
    378,
    390,
    382,
    375,
    386,
    388,
    387,
    389,
    391,
    392,
    391,
    395,
    403,
    406,
    406]

def baselineWitnessRow : Fin 65 → ℚ :=
  ![0,
    0,
    0,
    38,
    115,
    115,
    305 / 2,
    371 / 2,
    389 / 2,
    200,
    405 / 2,
    415 / 2,
    217,
    240,
    485 / 2,
    250,
    511 / 2,
    521 / 2,
    535 / 2,
    270,
    280,
    280,
    575 / 2,
    295,
    595 / 2,
    579 / 2,
    581 / 2,
    302,
    298,
    301,
    609 / 2,
    307,
    619 / 2,
    647 / 2,
    649 / 2,
    329,
    332,
    330,
    331,
    338,
    341,
    693 / 2,
    343,
    691 / 2,
    346,
    348,
    707 / 2,
    358,
    721 / 2,
    364,
    739 / 2,
    370,
    749 / 2,
    369,
    755 / 2,
    384,
    383,
    384,
    386,
    389,
    775 / 2,
    389,
    795 / 2,
    401,
    403]

def markerXLower : Fin 4 → ℚ := ![130,
    227,
    420,
    809]
def markerXUpper : Fin 4 → ℚ := ![135,
    233,
    426,
    812]
def markerEpoch : Fin 4 → ℕ := ![10,
    30,
    70,
    150]

def targetRowLower : ℚ := 393
def targetRowUpper : ℚ := 397
def secondRowLower : ℚ := 514
def secondRowUpper : ℚ := 520
def witnessTargetRow : ℚ := 15791 / 40

theorem prefix_upper_10 :
    ∀ i : Fin 65, i.val + 1 ≤ 10 → baselineUpper i ≤ 218 := by
  decide +kernel

theorem prefix_upper_30 :
    ∀ i : Fin 65, i.val + 1 ≤ 30 → baselineUpper i ≤ 320 := by
  decide +kernel

theorem prefix_upper_61 :
    ∀ i : Fin 65, i.val + 1 ≤ 61 → baselineUpper i ≤ 392 := by
  decide +kernel

theorem prefix_upper_65 : ∀ i : Fin 65, baselineUpper i ≤ 406 := by
  decide +kernel

/-- These entries show that the four displayed prefix upper bounds are attained
among the supplied row upper endpoints. They do not assert observed errors. -/
theorem prefix_upper_endpoints :
    baselineUpper 8 = 218 ∧ baselineUpper 27 = 320 ∧
    baselineUpper 59 = 392 ∧ baselineUpper 64 = 406 ∧
    baselineLower 64 = some 400 := by
  decide +kernel

/-- A finite consistency fact for the supplied row intervals. -/
theorem witness_rows : ∀ i : Fin 65,
    baselineWitnessRow i ≤ baselineUpper i ∧
    (match baselineLower i with
      | none => True
      | some lo => lo ≤ baselineWitnessRow i) := by
  intro i
  fin_cases i <;> norm_num [baselineWitnessRow, baselineUpper, baselineLower]

theorem witness_clipped_rows :
    ∀ i : Fin 65, i.val < 3 → baselineWitnessRow i = 0 := by
  decide +kernel

theorem lower_none_iff_clipped :
    ∀ i : Fin 65, baselineLower i = none ↔ i.val < 3 := by
  decide +kernel

end AdamW.ReportedImageNetAnytime.Data
