import AdamW.ExecutionPaperInputs

/-! Full widened cell readings from the pinned reported-input table.
These are conditional observations, not authenticated or replicated results.
Colour-scale censoring uses the percentage bounds 0 and 100. The contour
reading assumptions and unstated seed aggregation remain explicit premises.
-/

namespace AdamW.Execution.Paper.Surfaces.F1AdamwCosine

def sourceTableSha256 : String := "28b7590a3cc6dee87f2d08786cfbca257b8e49c14c95c716dff32b20a8c0ddd9"

def learningRate : Fin 11 → ℚ := ![(1 / 10), (1 / 20), (1 / 40), (1 / 80), (1 / 160), (1 / 320), (1 / 640), (1 / 1280), (1 / 2560), (1 / 5120), (1 / 10240)]

def decay : Fin 8 → ℚ := ![0, (1 / 32000), (1 / 16000), (1 / 8000), (1 / 4000), (1 / 2000), (1 / 1000), (1 / 500)]

def readings : Fin 11 → Fin 8 → Reading :=
  ![![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (13 / 2) (27 / 4) (by norm_num) contourReading, .figure (107 / 16) (111 / 16) (by norm_num) contourReading, .figure (25 / 4) (13 / 2) (by norm_num) contourReading, .figure (95 / 16) (99 / 16) (by norm_num) contourReading, .figure (11 / 2) (91 / 16) (by norm_num) contourReading, .figure (97 / 16) (101 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (51 / 8) (105 / 16) (by norm_num) contourReading, .figure (49 / 8) (101 / 16) (by norm_num) contourReading, .figure (89 / 16) (93 / 16) (by norm_num) contourReading, .figure (11 / 2) (91 / 16) (by norm_num) contourReading, .figure (73 / 16) (77 / 16) (by norm_num) contourReading, .figure 5 (21 / 4) (by norm_num) contourReading, .figure (97 / 16) (25 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (95 / 16) (49 / 8) (by norm_num) contourReading, .figure (93 / 16) 6 (by norm_num) contourReading, .figure (85 / 16) (89 / 16) (by norm_num) contourReading, .figure (19 / 4) 5 (by norm_num) contourReading, .figure (71 / 16) (75 / 16) (by norm_num) contourReading, .figure (73 / 16) (19 / 4) (by norm_num) contourReading, .figure (11 / 2) (23 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (45 / 8) (93 / 16) (by norm_num) contourReading, .figure (87 / 16) (45 / 8) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (73 / 16) (19 / 4) (by norm_num) contourReading, .figure (69 / 16) (9 / 2) (by norm_num) contourReading, .figure (35 / 8) (37 / 8) (by norm_num) contourReading, .figure (85 / 16) (11 / 2) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (11 / 2) (91 / 16) (by norm_num) contourReading, .figure (85 / 16) (11 / 2) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (9 / 2) (19 / 4) (by norm_num) contourReading, .figure (17 / 4) (71 / 16) (by norm_num) contourReading, .figure (69 / 16) (9 / 2) (by norm_num) contourReading, .figure (85 / 16) (89 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (83 / 16) (43 / 8) (by norm_num) contourReading, .figure (83 / 16) (43 / 8) (by norm_num) contourReading, .figure 5 (21 / 4) (by norm_num) contourReading, .figure (75 / 16) (79 / 16) (by norm_num) contourReading, .figure (15 / 4) 4 (by norm_num) contourReading, .figure (63 / 16) (33 / 8) (by norm_num) contourReading, .figure (81 / 16) (85 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (21 / 4) (87 / 16) (by norm_num) contourReading, .figure (79 / 16) (41 / 8) (by norm_num) contourReading, .figure (37 / 8) (77 / 16) (by norm_num) contourReading, .figure (35 / 8) (73 / 16) (by norm_num) contourReading, .figure (63 / 16) (33 / 8) (by norm_num) contourReading, .figure (61 / 16) (65 / 16) (by norm_num) contourReading, .figure (37 / 8) (77 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (11 / 2) (23 / 4) (by norm_num) contourReading, .figure (43 / 8) (89 / 16) (by norm_num) contourReading, .figure 5 (83 / 16) (by norm_num) contourReading, .figure (17 / 4) (71 / 16) (by norm_num) contourReading, .figure 4 (67 / 16) (by norm_num) contourReading, .figure (65 / 16) (17 / 4) (by norm_num) contourReading, .figure 5 (21 / 4) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (25 / 4) (13 / 2) (by norm_num) contourReading, .figure (23 / 4) (95 / 16) (by norm_num) contourReading, .figure (85 / 16) (89 / 16) (by norm_num) contourReading, .figure (19 / 4) 5 (by norm_num) contourReading, .figure (67 / 16) (35 / 8) (by norm_num) contourReading, .figure (9 / 2) (19 / 4) (by norm_num) contourReading, .figure (27 / 4) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading],
    ![.figure (55 / 8) 100 (by norm_num) contourReading, .figure (109 / 16) 100 (by norm_num) contourReading, .figure (101 / 16) (105 / 16) (by norm_num) contourReading, .figure (83 / 16) (87 / 16) (by norm_num) contourReading, .figure (73 / 16) (19 / 4) (by norm_num) contourReading, .figure (97 / 16) (101 / 16) (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading, .figure (55 / 8) 100 (by norm_num) contourReading]]

def observation (a : Fin 11) (d : Fin 8) : ReportedObservation where
  location := ⟨paper, "mADAMwithcosine.pdf", "43b2886b41a8868eef4aa26e5a221fc7edb3bea821830810e7efa50eb3ccf8ca",
    s!"F1-ADAMW-COSINE: learning-rate index {a.val}, decay index {d.val}"⟩
  meaning := surface100 .adamw decoupled (List.ofFn learningRate)
    (List.ofFn decay) .cosine (node (learningRate a) (decay d))
  reading := readings a d

end AdamW.Execution.Paper.Surfaces.F1AdamwCosine
