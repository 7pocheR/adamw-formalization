import AdamW.ReportedTrainingDisplayData

/-! Small independent kernel certificates for complete input blocks and every printed target. -/
namespace AdamW.ReportedTrainingDisplay.Checks

open AdamW.ReportedTrainingDisplay AdamW.ReportedTrainingDisplay.Data

theorem cifarAdamLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part0 = some 201 := by
  decide +kernel

theorem cifarAdamLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part2 = some 457 := by
  decide +kernel

theorem cifarAdamLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamLower_target0 :
    queryNat cifarAdamLower 1000000000000 = some 201 := by
  simp only [queryNat, cifarAdamLower, queryWith,
    cifarAdamLower_part0_target0,
    cifarAdamLower_part1_target0,
    cifarAdamLower_part2_target0,
    cifarAdamLower_part3_target0,
    cifarAdamLower_part4_target0,
    cifarAdamLower_part5_target0,
    cifarAdamLower_part6_target0,
    cifarAdamLower_part7_target0,
    cifarAdamLower_part8_target0,
    cifarAdamLower_part9_target0,
    cifarAdamLower_part10_target0,
    cifarAdamLower_part11_target0]
  decide +kernel

theorem cifarAdamLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part0 = some 231 := by
  decide +kernel

theorem cifarAdamLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part2 = some 457 := by
  decide +kernel

theorem cifarAdamLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamLower_target1 :
    queryNat cifarAdamLower 100000000000 = some 231 := by
  simp only [queryNat, cifarAdamLower, queryWith,
    cifarAdamLower_part0_target1,
    cifarAdamLower_part1_target1,
    cifarAdamLower_part2_target1,
    cifarAdamLower_part3_target1,
    cifarAdamLower_part4_target1,
    cifarAdamLower_part5_target1,
    cifarAdamLower_part6_target1,
    cifarAdamLower_part7_target1,
    cifarAdamLower_part8_target1,
    cifarAdamLower_part9_target1,
    cifarAdamLower_part10_target1,
    cifarAdamLower_part11_target1]
  decide +kernel

theorem cifarAdamLower_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part0 = some 265 := by
  decide +kernel

theorem cifarAdamLower_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part1 = some 431 := by
  decide +kernel

theorem cifarAdamLower_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part2 = none := by
  decide +kernel

theorem cifarAdamLower_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part3 = none := by
  decide +kernel

theorem cifarAdamLower_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part4 = some 755 := by
  decide +kernel

theorem cifarAdamLower_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part5 = none := by
  decide +kernel

theorem cifarAdamLower_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part6 = none := by
  decide +kernel

theorem cifarAdamLower_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part7 = some 1153 := by
  decide +kernel

theorem cifarAdamLower_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamLower_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamLower_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamLower_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamLower_target2 :
    queryNat cifarAdamLower 10000000000 = some 265 := by
  simp only [queryNat, cifarAdamLower, queryWith,
    cifarAdamLower_part0_target2,
    cifarAdamLower_part1_target2,
    cifarAdamLower_part2_target2,
    cifarAdamLower_part3_target2,
    cifarAdamLower_part4_target2,
    cifarAdamLower_part5_target2,
    cifarAdamLower_part6_target2,
    cifarAdamLower_part7_target2,
    cifarAdamLower_part8_target2,
    cifarAdamLower_part9_target2,
    cifarAdamLower_part10_target2,
    cifarAdamLower_part11_target2]
  decide +kernel

theorem cifarAdamLower_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part0 = none := by
  decide +kernel

theorem cifarAdamLower_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part1 = none := by
  decide +kernel

theorem cifarAdamLower_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part2 = none := by
  decide +kernel

theorem cifarAdamLower_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part3 = none := by
  decide +kernel

theorem cifarAdamLower_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part4 = some 755 := by
  decide +kernel

theorem cifarAdamLower_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part5 = none := by
  decide +kernel

theorem cifarAdamLower_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part6 = none := by
  decide +kernel

theorem cifarAdamLower_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part7 = none := by
  decide +kernel

theorem cifarAdamLower_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part8 = none := by
  decide +kernel

theorem cifarAdamLower_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part9 = none := by
  decide +kernel

theorem cifarAdamLower_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part10 = some 1495 := by
  decide +kernel

theorem cifarAdamLower_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamLower_target3 :
    queryNat cifarAdamLower 1000000000 = some 755 := by
  simp only [queryNat, cifarAdamLower, queryWith,
    cifarAdamLower_part0_target3,
    cifarAdamLower_part1_target3,
    cifarAdamLower_part2_target3,
    cifarAdamLower_part3_target3,
    cifarAdamLower_part4_target3,
    cifarAdamLower_part5_target3,
    cifarAdamLower_part6_target3,
    cifarAdamLower_part7_target3,
    cifarAdamLower_part8_target3,
    cifarAdamLower_part9_target3,
    cifarAdamLower_part10_target3,
    cifarAdamLower_part11_target3]
  decide +kernel

theorem cifarAdamLower_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part0 = none := by
  decide +kernel

theorem cifarAdamLower_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part1 = none := by
  decide +kernel

theorem cifarAdamLower_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part2 = none := by
  decide +kernel

theorem cifarAdamLower_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part3 = none := by
  decide +kernel

theorem cifarAdamLower_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part4 = none := by
  decide +kernel

theorem cifarAdamLower_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part5 = none := by
  decide +kernel

theorem cifarAdamLower_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part6 = none := by
  decide +kernel

theorem cifarAdamLower_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part7 = none := by
  decide +kernel

theorem cifarAdamLower_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part8 = none := by
  decide +kernel

theorem cifarAdamLower_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part9 = none := by
  decide +kernel

theorem cifarAdamLower_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part10 = none := by
  decide +kernel

theorem cifarAdamLower_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamLower_part11 = none := by
  decide +kernel

theorem cifarAdamLower_target4 :
    queryNat cifarAdamLower 100000000 = none := by
  simp only [queryNat, cifarAdamLower, queryWith,
    cifarAdamLower_part0_target4,
    cifarAdamLower_part1_target4,
    cifarAdamLower_part2_target4,
    cifarAdamLower_part3_target4,
    cifarAdamLower_part4_target4,
    cifarAdamLower_part5_target4,
    cifarAdamLower_part6_target4,
    cifarAdamLower_part7_target4,
    cifarAdamLower_part8_target4,
    cifarAdamLower_part9_target4,
    cifarAdamLower_part10_target4,
    cifarAdamLower_part11_target4]
  decide +kernel

theorem cifarAdamUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part0 = some 248 := by
  decide +kernel

theorem cifarAdamUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part1 = some 422 := by
  decide +kernel

theorem cifarAdamUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part2 = some 566 := by
  decide +kernel

theorem cifarAdamUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part3 = some 838 := by
  decide +kernel

theorem cifarAdamUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part4 = some 1020 := by
  decide +kernel

theorem cifarAdamUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part5 = some 1204 := by
  decide +kernel

theorem cifarAdamUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part6 = some 1348 := by
  decide +kernel

theorem cifarAdamUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part7 = some 1490 := by
  decide +kernel

theorem cifarAdamUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part8 = some 216 := by
  decide +kernel

theorem cifarAdamUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part9 = some 302 := by
  decide +kernel

theorem cifarAdamUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part10 = some 430 := by
  decide +kernel

theorem cifarAdamUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part11 = some 558 := by
  decide +kernel

theorem cifarAdamUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part12 = some 686 := by
  decide +kernel

theorem cifarAdamUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part13 = some 814 := by
  decide +kernel

theorem cifarAdamUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part14 = some 942 := by
  decide +kernel

theorem cifarAdamUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part15 = some 1070 := by
  decide +kernel

theorem cifarAdamUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part16 = some 1198 := by
  decide +kernel

theorem cifarAdamUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part17 = some 1326 := by
  decide +kernel

theorem cifarAdamUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part18 = some 1454 := by
  decide +kernel

theorem cifarAdamUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamUpper_part19 = some 1582 := by
  decide +kernel

theorem cifarAdamUpper_target0 :
    queryNat cifarAdamUpper 1000000000000 = some 216 := by
  simp only [queryNat, cifarAdamUpper, queryWith,
    cifarAdamUpper_part0_target0,
    cifarAdamUpper_part1_target0,
    cifarAdamUpper_part2_target0,
    cifarAdamUpper_part3_target0,
    cifarAdamUpper_part4_target0,
    cifarAdamUpper_part5_target0,
    cifarAdamUpper_part6_target0,
    cifarAdamUpper_part7_target0,
    cifarAdamUpper_part8_target0,
    cifarAdamUpper_part9_target0,
    cifarAdamUpper_part10_target0,
    cifarAdamUpper_part11_target0,
    cifarAdamUpper_part12_target0,
    cifarAdamUpper_part13_target0,
    cifarAdamUpper_part14_target0,
    cifarAdamUpper_part15_target0,
    cifarAdamUpper_part16_target0,
    cifarAdamUpper_part17_target0,
    cifarAdamUpper_part18_target0,
    cifarAdamUpper_part19_target0]
  decide +kernel

theorem cifarAdamUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part0 = some 268 := by
  decide +kernel

theorem cifarAdamUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part1 = some 422 := by
  decide +kernel

theorem cifarAdamUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part2 = some 566 := by
  decide +kernel

theorem cifarAdamUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part3 = some 838 := by
  decide +kernel

theorem cifarAdamUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part4 = some 1020 := by
  decide +kernel

theorem cifarAdamUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part5 = some 1204 := by
  decide +kernel

theorem cifarAdamUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part6 = some 1348 := by
  decide +kernel

theorem cifarAdamUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part7 = some 1490 := by
  decide +kernel

theorem cifarAdamUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part8 = some 294 := by
  decide +kernel

theorem cifarAdamUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part9 = some 302 := by
  decide +kernel

theorem cifarAdamUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part10 = some 430 := by
  decide +kernel

theorem cifarAdamUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part11 = some 558 := by
  decide +kernel

theorem cifarAdamUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part12 = some 686 := by
  decide +kernel

theorem cifarAdamUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part13 = some 814 := by
  decide +kernel

theorem cifarAdamUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part14 = some 942 := by
  decide +kernel

theorem cifarAdamUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part15 = some 1070 := by
  decide +kernel

theorem cifarAdamUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part16 = some 1198 := by
  decide +kernel

theorem cifarAdamUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part17 = some 1326 := by
  decide +kernel

theorem cifarAdamUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part18 = some 1454 := by
  decide +kernel

theorem cifarAdamUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamUpper_part19 = some 1582 := by
  decide +kernel

theorem cifarAdamUpper_target1 :
    queryNat cifarAdamUpper 100000000000 = some 268 := by
  simp only [queryNat, cifarAdamUpper, queryWith,
    cifarAdamUpper_part0_target1,
    cifarAdamUpper_part1_target1,
    cifarAdamUpper_part2_target1,
    cifarAdamUpper_part3_target1,
    cifarAdamUpper_part4_target1,
    cifarAdamUpper_part5_target1,
    cifarAdamUpper_part6_target1,
    cifarAdamUpper_part7_target1,
    cifarAdamUpper_part8_target1,
    cifarAdamUpper_part9_target1,
    cifarAdamUpper_part10_target1,
    cifarAdamUpper_part11_target1,
    cifarAdamUpper_part12_target1,
    cifarAdamUpper_part13_target1,
    cifarAdamUpper_part14_target1,
    cifarAdamUpper_part15_target1,
    cifarAdamUpper_part16_target1,
    cifarAdamUpper_part17_target1,
    cifarAdamUpper_part18_target1,
    cifarAdamUpper_part19_target1]
  decide +kernel

theorem cifarAdamUpper_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part0 = none := by
  decide +kernel

theorem cifarAdamUpper_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part1 = none := by
  decide +kernel

theorem cifarAdamUpper_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part2 = none := by
  decide +kernel

theorem cifarAdamUpper_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part3 = none := by
  decide +kernel

theorem cifarAdamUpper_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part4 = none := by
  decide +kernel

theorem cifarAdamUpper_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part5 = some 1218 := by
  decide +kernel

theorem cifarAdamUpper_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part6 = some 1348 := by
  decide +kernel

theorem cifarAdamUpper_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part7 = some 1490 := by
  decide +kernel

theorem cifarAdamUpper_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part8 = some 1618 := by
  decide +kernel

theorem cifarAdamUpper_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part9 = none := by
  decide +kernel

theorem cifarAdamUpper_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part10 = none := by
  decide +kernel

theorem cifarAdamUpper_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part11 = none := by
  decide +kernel

theorem cifarAdamUpper_part12_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part12 = none := by
  decide +kernel

theorem cifarAdamUpper_part13_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part13 = none := by
  decide +kernel

theorem cifarAdamUpper_part14_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part14 = none := by
  decide +kernel

theorem cifarAdamUpper_part15_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part15 = none := by
  decide +kernel

theorem cifarAdamUpper_part16_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part16 = some 1226 := by
  decide +kernel

theorem cifarAdamUpper_part17_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part17 = some 1326 := by
  decide +kernel

theorem cifarAdamUpper_part18_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part18 = some 1454 := by
  decide +kernel

theorem cifarAdamUpper_part19_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamUpper_part19 = some 1582 := by
  decide +kernel

theorem cifarAdamUpper_target2 :
    queryNat cifarAdamUpper 10000000000 = some 1218 := by
  simp only [queryNat, cifarAdamUpper, queryWith,
    cifarAdamUpper_part0_target2,
    cifarAdamUpper_part1_target2,
    cifarAdamUpper_part2_target2,
    cifarAdamUpper_part3_target2,
    cifarAdamUpper_part4_target2,
    cifarAdamUpper_part5_target2,
    cifarAdamUpper_part6_target2,
    cifarAdamUpper_part7_target2,
    cifarAdamUpper_part8_target2,
    cifarAdamUpper_part9_target2,
    cifarAdamUpper_part10_target2,
    cifarAdamUpper_part11_target2,
    cifarAdamUpper_part12_target2,
    cifarAdamUpper_part13_target2,
    cifarAdamUpper_part14_target2,
    cifarAdamUpper_part15_target2,
    cifarAdamUpper_part16_target2,
    cifarAdamUpper_part17_target2,
    cifarAdamUpper_part18_target2,
    cifarAdamUpper_part19_target2]
  decide +kernel

theorem cifarAdamUpper_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part0 = none := by
  decide +kernel

theorem cifarAdamUpper_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part1 = none := by
  decide +kernel

theorem cifarAdamUpper_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part2 = none := by
  decide +kernel

theorem cifarAdamUpper_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part3 = none := by
  decide +kernel

theorem cifarAdamUpper_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part4 = none := by
  decide +kernel

theorem cifarAdamUpper_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part5 = none := by
  decide +kernel

theorem cifarAdamUpper_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part6 = none := by
  decide +kernel

theorem cifarAdamUpper_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part7 = some 1526 := by
  decide +kernel

theorem cifarAdamUpper_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part8 = some 1618 := by
  decide +kernel

theorem cifarAdamUpper_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part9 = none := by
  decide +kernel

theorem cifarAdamUpper_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part10 = none := by
  decide +kernel

theorem cifarAdamUpper_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part11 = none := by
  decide +kernel

theorem cifarAdamUpper_part12_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part12 = none := by
  decide +kernel

theorem cifarAdamUpper_part13_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part13 = none := by
  decide +kernel

theorem cifarAdamUpper_part14_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part14 = none := by
  decide +kernel

theorem cifarAdamUpper_part15_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part15 = none := by
  decide +kernel

theorem cifarAdamUpper_part16_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part16 = none := by
  decide +kernel

theorem cifarAdamUpper_part17_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part17 = none := by
  decide +kernel

theorem cifarAdamUpper_part18_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part18 = some 1538 := by
  decide +kernel

theorem cifarAdamUpper_part19_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamUpper_part19 = some 1582 := by
  decide +kernel

theorem cifarAdamUpper_target3 :
    queryNat cifarAdamUpper 1000000000 = some 1526 := by
  simp only [queryNat, cifarAdamUpper, queryWith,
    cifarAdamUpper_part0_target3,
    cifarAdamUpper_part1_target3,
    cifarAdamUpper_part2_target3,
    cifarAdamUpper_part3_target3,
    cifarAdamUpper_part4_target3,
    cifarAdamUpper_part5_target3,
    cifarAdamUpper_part6_target3,
    cifarAdamUpper_part7_target3,
    cifarAdamUpper_part8_target3,
    cifarAdamUpper_part9_target3,
    cifarAdamUpper_part10_target3,
    cifarAdamUpper_part11_target3,
    cifarAdamUpper_part12_target3,
    cifarAdamUpper_part13_target3,
    cifarAdamUpper_part14_target3,
    cifarAdamUpper_part15_target3,
    cifarAdamUpper_part16_target3,
    cifarAdamUpper_part17_target3,
    cifarAdamUpper_part18_target3,
    cifarAdamUpper_part19_target3]
  decide +kernel

theorem cifarAdamUpper_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part0 = none := by
  decide +kernel

theorem cifarAdamUpper_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part1 = none := by
  decide +kernel

theorem cifarAdamUpper_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part2 = none := by
  decide +kernel

theorem cifarAdamUpper_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part3 = none := by
  decide +kernel

theorem cifarAdamUpper_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part4 = none := by
  decide +kernel

theorem cifarAdamUpper_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part5 = none := by
  decide +kernel

theorem cifarAdamUpper_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part6 = none := by
  decide +kernel

theorem cifarAdamUpper_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part7 = none := by
  decide +kernel

theorem cifarAdamUpper_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part8 = none := by
  decide +kernel

theorem cifarAdamUpper_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part9 = none := by
  decide +kernel

theorem cifarAdamUpper_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part10 = none := by
  decide +kernel

theorem cifarAdamUpper_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part11 = none := by
  decide +kernel

theorem cifarAdamUpper_part12_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part12 = none := by
  decide +kernel

theorem cifarAdamUpper_part13_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part13 = none := by
  decide +kernel

theorem cifarAdamUpper_part14_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part14 = none := by
  decide +kernel

theorem cifarAdamUpper_part15_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part15 = none := by
  decide +kernel

theorem cifarAdamUpper_part16_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part16 = none := by
  decide +kernel

theorem cifarAdamUpper_part17_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part17 = none := by
  decide +kernel

theorem cifarAdamUpper_part18_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part18 = none := by
  decide +kernel

theorem cifarAdamUpper_part19_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamUpper_part19 = none := by
  decide +kernel

theorem cifarAdamUpper_target4 :
    queryNat cifarAdamUpper 100000000 = none := by
  simp only [queryNat, cifarAdamUpper, queryWith,
    cifarAdamUpper_part0_target4,
    cifarAdamUpper_part1_target4,
    cifarAdamUpper_part2_target4,
    cifarAdamUpper_part3_target4,
    cifarAdamUpper_part4_target4,
    cifarAdamUpper_part5_target4,
    cifarAdamUpper_part6_target4,
    cifarAdamUpper_part7_target4,
    cifarAdamUpper_part8_target4,
    cifarAdamUpper_part9_target4,
    cifarAdamUpper_part10_target4,
    cifarAdamUpper_part11_target4,
    cifarAdamUpper_part12_target4,
    cifarAdamUpper_part13_target4,
    cifarAdamUpper_part14_target4,
    cifarAdamUpper_part15_target4,
    cifarAdamUpper_part16_target4,
    cifarAdamUpper_part17_target4,
    cifarAdamUpper_part18_target4,
    cifarAdamUpper_part19_target4]
  decide +kernel

theorem cifarAdamWLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part0 = some 201 := by
  decide +kernel

theorem cifarAdamWLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamWLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part2 = some 457 := by
  decide +kernel

theorem cifarAdamWLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamWLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamWLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamWLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamWLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamWLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamWLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamWLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamWLower_target0 :
    queryNat cifarAdamWLower 1000000000000 = some 201 := by
  simp only [queryNat, cifarAdamWLower, queryWith,
    cifarAdamWLower_part0_target0,
    cifarAdamWLower_part1_target0,
    cifarAdamWLower_part2_target0,
    cifarAdamWLower_part3_target0,
    cifarAdamWLower_part4_target0,
    cifarAdamWLower_part5_target0,
    cifarAdamWLower_part6_target0,
    cifarAdamWLower_part7_target0,
    cifarAdamWLower_part8_target0,
    cifarAdamWLower_part9_target0,
    cifarAdamWLower_part10_target0,
    cifarAdamWLower_part11_target0]
  decide +kernel

theorem cifarAdamWLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part0 = some 231 := by
  decide +kernel

theorem cifarAdamWLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamWLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part2 = some 457 := by
  decide +kernel

theorem cifarAdamWLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamWLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamWLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamWLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamWLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamWLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamWLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamWLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamWLower_target1 :
    queryNat cifarAdamWLower 100000000000 = some 231 := by
  simp only [queryNat, cifarAdamWLower, queryWith,
    cifarAdamWLower_part0_target1,
    cifarAdamWLower_part1_target1,
    cifarAdamWLower_part2_target1,
    cifarAdamWLower_part3_target1,
    cifarAdamWLower_part4_target1,
    cifarAdamWLower_part5_target1,
    cifarAdamWLower_part6_target1,
    cifarAdamWLower_part7_target1,
    cifarAdamWLower_part8_target1,
    cifarAdamWLower_part9_target1,
    cifarAdamWLower_part10_target1,
    cifarAdamWLower_part11_target1]
  decide +kernel

theorem cifarAdamWLower_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part0 = some 259 := by
  decide +kernel

theorem cifarAdamWLower_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part1 = some 431 := by
  decide +kernel

theorem cifarAdamWLower_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part2 = none := by
  decide +kernel

theorem cifarAdamWLower_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part3 = none := by
  decide +kernel

theorem cifarAdamWLower_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part4 = some 755 := by
  decide +kernel

theorem cifarAdamWLower_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part5 = none := by
  decide +kernel

theorem cifarAdamWLower_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part6 = none := by
  decide +kernel

theorem cifarAdamWLower_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part7 = some 1153 := by
  decide +kernel

theorem cifarAdamWLower_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamWLower_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWLower_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamWLower_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamWLower_target2 :
    queryNat cifarAdamWLower 10000000000 = some 259 := by
  simp only [queryNat, cifarAdamWLower, queryWith,
    cifarAdamWLower_part0_target2,
    cifarAdamWLower_part1_target2,
    cifarAdamWLower_part2_target2,
    cifarAdamWLower_part3_target2,
    cifarAdamWLower_part4_target2,
    cifarAdamWLower_part5_target2,
    cifarAdamWLower_part6_target2,
    cifarAdamWLower_part7_target2,
    cifarAdamWLower_part8_target2,
    cifarAdamWLower_part9_target2,
    cifarAdamWLower_part10_target2,
    cifarAdamWLower_part11_target2]
  decide +kernel

theorem cifarAdamWLower_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part0 = none := by
  decide +kernel

theorem cifarAdamWLower_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part1 = none := by
  decide +kernel

theorem cifarAdamWLower_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part2 = none := by
  decide +kernel

theorem cifarAdamWLower_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part3 = none := by
  decide +kernel

theorem cifarAdamWLower_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part4 = some 755 := by
  decide +kernel

theorem cifarAdamWLower_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part5 = none := by
  decide +kernel

theorem cifarAdamWLower_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part6 = none := by
  decide +kernel

theorem cifarAdamWLower_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part7 = none := by
  decide +kernel

theorem cifarAdamWLower_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part8 = none := by
  decide +kernel

theorem cifarAdamWLower_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part9 = some 1431 := by
  decide +kernel

theorem cifarAdamWLower_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarAdamWLower_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamWLower_target3 :
    queryNat cifarAdamWLower 1000000000 = some 755 := by
  simp only [queryNat, cifarAdamWLower, queryWith,
    cifarAdamWLower_part0_target3,
    cifarAdamWLower_part1_target3,
    cifarAdamWLower_part2_target3,
    cifarAdamWLower_part3_target3,
    cifarAdamWLower_part4_target3,
    cifarAdamWLower_part5_target3,
    cifarAdamWLower_part6_target3,
    cifarAdamWLower_part7_target3,
    cifarAdamWLower_part8_target3,
    cifarAdamWLower_part9_target3,
    cifarAdamWLower_part10_target3,
    cifarAdamWLower_part11_target3]
  decide +kernel

theorem cifarAdamWLower_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part0 = none := by
  decide +kernel

theorem cifarAdamWLower_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part1 = none := by
  decide +kernel

theorem cifarAdamWLower_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part2 = none := by
  decide +kernel

theorem cifarAdamWLower_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part3 = none := by
  decide +kernel

theorem cifarAdamWLower_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part4 = none := by
  decide +kernel

theorem cifarAdamWLower_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part5 = none := by
  decide +kernel

theorem cifarAdamWLower_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part6 = none := by
  decide +kernel

theorem cifarAdamWLower_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part7 = none := by
  decide +kernel

theorem cifarAdamWLower_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part8 = none := by
  decide +kernel

theorem cifarAdamWLower_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part9 = none := by
  decide +kernel

theorem cifarAdamWLower_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part10 = some 1567 := by
  decide +kernel

theorem cifarAdamWLower_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarAdamWLower_target4 :
    queryNat cifarAdamWLower 100000000 = some 1567 := by
  simp only [queryNat, cifarAdamWLower, queryWith,
    cifarAdamWLower_part0_target4,
    cifarAdamWLower_part1_target4,
    cifarAdamWLower_part2_target4,
    cifarAdamWLower_part3_target4,
    cifarAdamWLower_part4_target4,
    cifarAdamWLower_part5_target4,
    cifarAdamWLower_part6_target4,
    cifarAdamWLower_part7_target4,
    cifarAdamWLower_part8_target4,
    cifarAdamWLower_part9_target4,
    cifarAdamWLower_part10_target4,
    cifarAdamWLower_part11_target4]
  decide +kernel

theorem cifarAdamWUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part0 = some 210 := by
  decide +kernel

theorem cifarAdamWUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part1 = some 380 := by
  decide +kernel

theorem cifarAdamWUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part2 = some 528 := by
  decide +kernel

theorem cifarAdamWUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part3 = some 674 := by
  decide +kernel

theorem cifarAdamWUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part4 = some 814 := by
  decide +kernel

theorem cifarAdamWUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part5 = some 942 := by
  decide +kernel

theorem cifarAdamWUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part6 = some 1070 := by
  decide +kernel

theorem cifarAdamWUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part7 = some 1198 := by
  decide +kernel

theorem cifarAdamWUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part8 = some 1346 := by
  decide +kernel

theorem cifarAdamWUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part9 = some 1494 := by
  decide +kernel

theorem cifarAdamWUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part10 = some 216 := by
  decide +kernel

theorem cifarAdamWUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part11 = some 306 := by
  decide +kernel

theorem cifarAdamWUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part12 = some 434 := by
  decide +kernel

theorem cifarAdamWUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part13 = some 562 := by
  decide +kernel

theorem cifarAdamWUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part14 = some 690 := by
  decide +kernel

theorem cifarAdamWUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part15 = some 818 := by
  decide +kernel

theorem cifarAdamWUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part16 = some 946 := by
  decide +kernel

theorem cifarAdamWUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part17 = some 1074 := by
  decide +kernel

theorem cifarAdamWUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part18 = some 1202 := by
  decide +kernel

theorem cifarAdamWUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part19 = some 1330 := by
  decide +kernel

theorem cifarAdamWUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part20 = some 1458 := by
  decide +kernel

theorem cifarAdamWUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWUpper_part21 = some 1586 := by
  decide +kernel

theorem cifarAdamWUpper_target0 :
    queryNat cifarAdamWUpper 1000000000000 = some 210 := by
  simp only [queryNat, cifarAdamWUpper, queryWith,
    cifarAdamWUpper_part0_target0,
    cifarAdamWUpper_part1_target0,
    cifarAdamWUpper_part2_target0,
    cifarAdamWUpper_part3_target0,
    cifarAdamWUpper_part4_target0,
    cifarAdamWUpper_part5_target0,
    cifarAdamWUpper_part6_target0,
    cifarAdamWUpper_part7_target0,
    cifarAdamWUpper_part8_target0,
    cifarAdamWUpper_part9_target0,
    cifarAdamWUpper_part10_target0,
    cifarAdamWUpper_part11_target0,
    cifarAdamWUpper_part12_target0,
    cifarAdamWUpper_part13_target0,
    cifarAdamWUpper_part14_target0,
    cifarAdamWUpper_part15_target0,
    cifarAdamWUpper_part16_target0,
    cifarAdamWUpper_part17_target0,
    cifarAdamWUpper_part18_target0,
    cifarAdamWUpper_part19_target0,
    cifarAdamWUpper_part20_target0,
    cifarAdamWUpper_part21_target0]
  decide +kernel

theorem cifarAdamWUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part0 = some 270 := by
  decide +kernel

theorem cifarAdamWUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part1 = some 380 := by
  decide +kernel

theorem cifarAdamWUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part2 = some 528 := by
  decide +kernel

theorem cifarAdamWUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part3 = some 674 := by
  decide +kernel

theorem cifarAdamWUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part4 = some 814 := by
  decide +kernel

theorem cifarAdamWUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part5 = some 942 := by
  decide +kernel

theorem cifarAdamWUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part6 = some 1070 := by
  decide +kernel

theorem cifarAdamWUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part7 = some 1198 := by
  decide +kernel

theorem cifarAdamWUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part8 = some 1346 := by
  decide +kernel

theorem cifarAdamWUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part9 = some 1494 := by
  decide +kernel

theorem cifarAdamWUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part10 = some 294 := by
  decide +kernel

theorem cifarAdamWUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part11 = some 306 := by
  decide +kernel

theorem cifarAdamWUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part12 = some 456 := by
  decide +kernel

theorem cifarAdamWUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part13 = some 562 := by
  decide +kernel

theorem cifarAdamWUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part14 = some 690 := by
  decide +kernel

theorem cifarAdamWUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part15 = some 818 := by
  decide +kernel

theorem cifarAdamWUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part16 = some 946 := by
  decide +kernel

theorem cifarAdamWUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part17 = some 1074 := by
  decide +kernel

theorem cifarAdamWUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part18 = some 1202 := by
  decide +kernel

theorem cifarAdamWUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part19 = some 1330 := by
  decide +kernel

theorem cifarAdamWUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part20 = some 1458 := by
  decide +kernel

theorem cifarAdamWUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWUpper_part21 = some 1586 := by
  decide +kernel

theorem cifarAdamWUpper_target1 :
    queryNat cifarAdamWUpper 100000000000 = some 270 := by
  simp only [queryNat, cifarAdamWUpper, queryWith,
    cifarAdamWUpper_part0_target1,
    cifarAdamWUpper_part1_target1,
    cifarAdamWUpper_part2_target1,
    cifarAdamWUpper_part3_target1,
    cifarAdamWUpper_part4_target1,
    cifarAdamWUpper_part5_target1,
    cifarAdamWUpper_part6_target1,
    cifarAdamWUpper_part7_target1,
    cifarAdamWUpper_part8_target1,
    cifarAdamWUpper_part9_target1,
    cifarAdamWUpper_part10_target1,
    cifarAdamWUpper_part11_target1,
    cifarAdamWUpper_part12_target1,
    cifarAdamWUpper_part13_target1,
    cifarAdamWUpper_part14_target1,
    cifarAdamWUpper_part15_target1,
    cifarAdamWUpper_part16_target1,
    cifarAdamWUpper_part17_target1,
    cifarAdamWUpper_part18_target1,
    cifarAdamWUpper_part19_target1,
    cifarAdamWUpper_part20_target1,
    cifarAdamWUpper_part21_target1]
  decide +kernel

theorem cifarAdamWUpper_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part0 = none := by
  decide +kernel

theorem cifarAdamWUpper_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part1 = none := by
  decide +kernel

theorem cifarAdamWUpper_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWUpper_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part3 = none := by
  decide +kernel

theorem cifarAdamWUpper_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part4 = none := by
  decide +kernel

theorem cifarAdamWUpper_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWUpper_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWUpper_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part7 = some 1204 := by
  decide +kernel

theorem cifarAdamWUpper_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part8 = some 1346 := by
  decide +kernel

theorem cifarAdamWUpper_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part9 = some 1494 := by
  decide +kernel

theorem cifarAdamWUpper_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part10 = some 1622 := by
  decide +kernel

theorem cifarAdamWUpper_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWUpper_part12_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWUpper_part13_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part13 = none := by
  decide +kernel

theorem cifarAdamWUpper_part14_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWUpper_part15_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWUpper_part16_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWUpper_part17_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part17 = none := by
  decide +kernel

theorem cifarAdamWUpper_part18_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part18 = some 1218 := by
  decide +kernel

theorem cifarAdamWUpper_part19_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part19 = some 1330 := by
  decide +kernel

theorem cifarAdamWUpper_part20_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part20 = some 1458 := by
  decide +kernel

theorem cifarAdamWUpper_part21_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWUpper_part21 = some 1586 := by
  decide +kernel

theorem cifarAdamWUpper_target2 :
    queryNat cifarAdamWUpper 10000000000 = some 1204 := by
  simp only [queryNat, cifarAdamWUpper, queryWith,
    cifarAdamWUpper_part0_target2,
    cifarAdamWUpper_part1_target2,
    cifarAdamWUpper_part2_target2,
    cifarAdamWUpper_part3_target2,
    cifarAdamWUpper_part4_target2,
    cifarAdamWUpper_part5_target2,
    cifarAdamWUpper_part6_target2,
    cifarAdamWUpper_part7_target2,
    cifarAdamWUpper_part8_target2,
    cifarAdamWUpper_part9_target2,
    cifarAdamWUpper_part10_target2,
    cifarAdamWUpper_part11_target2,
    cifarAdamWUpper_part12_target2,
    cifarAdamWUpper_part13_target2,
    cifarAdamWUpper_part14_target2,
    cifarAdamWUpper_part15_target2,
    cifarAdamWUpper_part16_target2,
    cifarAdamWUpper_part17_target2,
    cifarAdamWUpper_part18_target2,
    cifarAdamWUpper_part19_target2,
    cifarAdamWUpper_part20_target2,
    cifarAdamWUpper_part21_target2]
  decide +kernel

theorem cifarAdamWUpper_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part0 = none := by
  decide +kernel

theorem cifarAdamWUpper_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part1 = none := by
  decide +kernel

theorem cifarAdamWUpper_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWUpper_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part3 = none := by
  decide +kernel

theorem cifarAdamWUpper_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part4 = none := by
  decide +kernel

theorem cifarAdamWUpper_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWUpper_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWUpper_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part7 = none := by
  decide +kernel

theorem cifarAdamWUpper_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part8 = some 1468 := by
  decide +kernel

theorem cifarAdamWUpper_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part9 = some 1494 := by
  decide +kernel

theorem cifarAdamWUpper_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part10 = some 1622 := by
  decide +kernel

theorem cifarAdamWUpper_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWUpper_part12_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWUpper_part13_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part13 = none := by
  decide +kernel

theorem cifarAdamWUpper_part14_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWUpper_part15_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWUpper_part16_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWUpper_part17_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part17 = none := by
  decide +kernel

theorem cifarAdamWUpper_part18_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part18 = none := by
  decide +kernel

theorem cifarAdamWUpper_part19_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part19 = none := by
  decide +kernel

theorem cifarAdamWUpper_part20_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part20 = some 1480 := by
  decide +kernel

theorem cifarAdamWUpper_part21_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWUpper_part21 = some 1586 := by
  decide +kernel

theorem cifarAdamWUpper_target3 :
    queryNat cifarAdamWUpper 1000000000 = some 1468 := by
  simp only [queryNat, cifarAdamWUpper, queryWith,
    cifarAdamWUpper_part0_target3,
    cifarAdamWUpper_part1_target3,
    cifarAdamWUpper_part2_target3,
    cifarAdamWUpper_part3_target3,
    cifarAdamWUpper_part4_target3,
    cifarAdamWUpper_part5_target3,
    cifarAdamWUpper_part6_target3,
    cifarAdamWUpper_part7_target3,
    cifarAdamWUpper_part8_target3,
    cifarAdamWUpper_part9_target3,
    cifarAdamWUpper_part10_target3,
    cifarAdamWUpper_part11_target3,
    cifarAdamWUpper_part12_target3,
    cifarAdamWUpper_part13_target3,
    cifarAdamWUpper_part14_target3,
    cifarAdamWUpper_part15_target3,
    cifarAdamWUpper_part16_target3,
    cifarAdamWUpper_part17_target3,
    cifarAdamWUpper_part18_target3,
    cifarAdamWUpper_part19_target3,
    cifarAdamWUpper_part20_target3,
    cifarAdamWUpper_part21_target3]
  decide +kernel

theorem cifarAdamWUpper_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part0 = none := by
  decide +kernel

theorem cifarAdamWUpper_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part1 = none := by
  decide +kernel

theorem cifarAdamWUpper_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWUpper_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part3 = none := by
  decide +kernel

theorem cifarAdamWUpper_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part4 = none := by
  decide +kernel

theorem cifarAdamWUpper_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWUpper_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWUpper_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part7 = none := by
  decide +kernel

theorem cifarAdamWUpper_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part8 = none := by
  decide +kernel

theorem cifarAdamWUpper_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part9 = some 1586 := by
  decide +kernel

theorem cifarAdamWUpper_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part10 = some 1622 := by
  decide +kernel

theorem cifarAdamWUpper_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWUpper_part12_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWUpper_part13_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part13 = none := by
  decide +kernel

theorem cifarAdamWUpper_part14_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWUpper_part15_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWUpper_part16_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWUpper_part17_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part17 = none := by
  decide +kernel

theorem cifarAdamWUpper_part18_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part18 = none := by
  decide +kernel

theorem cifarAdamWUpper_part19_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part19 = none := by
  decide +kernel

theorem cifarAdamWUpper_part20_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part20 = none := by
  decide +kernel

theorem cifarAdamWUpper_part21_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWUpper_part21 = some 1598 := by
  decide +kernel

theorem cifarAdamWUpper_target4 :
    queryNat cifarAdamWUpper 100000000 = some 1586 := by
  simp only [queryNat, cifarAdamWUpper, queryWith,
    cifarAdamWUpper_part0_target4,
    cifarAdamWUpper_part1_target4,
    cifarAdamWUpper_part2_target4,
    cifarAdamWUpper_part3_target4,
    cifarAdamWUpper_part4_target4,
    cifarAdamWUpper_part5_target4,
    cifarAdamWUpper_part6_target4,
    cifarAdamWUpper_part7_target4,
    cifarAdamWUpper_part8_target4,
    cifarAdamWUpper_part9_target4,
    cifarAdamWUpper_part10_target4,
    cifarAdamWUpper_part11_target4,
    cifarAdamWUpper_part12_target4,
    cifarAdamWUpper_part13_target4,
    cifarAdamWUpper_part14_target4,
    cifarAdamWUpper_part15_target4,
    cifarAdamWUpper_part16_target4,
    cifarAdamWUpper_part17_target4,
    cifarAdamWUpper_part18_target4,
    cifarAdamWUpper_part19_target4,
    cifarAdamWUpper_part20_target4,
    cifarAdamWUpper_part21_target4]
  decide +kernel

theorem cifarAdamWRLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part0 = some 201 := by
  decide +kernel

theorem cifarAdamWRLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamWRLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part2 = some 457 := by
  decide +kernel

theorem cifarAdamWRLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamWRLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamWRLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamWRLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamWRLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamWRLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamWRLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWRLower_target0 :
    queryNat cifarAdamWRLower 1000000000000 = some 201 := by
  simp only [queryNat, cifarAdamWRLower, queryWith,
    cifarAdamWRLower_part0_target0,
    cifarAdamWRLower_part1_target0,
    cifarAdamWRLower_part2_target0,
    cifarAdamWRLower_part3_target0,
    cifarAdamWRLower_part4_target0,
    cifarAdamWRLower_part5_target0,
    cifarAdamWRLower_part6_target0,
    cifarAdamWRLower_part7_target0,
    cifarAdamWRLower_part8_target0,
    cifarAdamWRLower_part9_target0]
  decide +kernel

theorem cifarAdamWRLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part0 = some 231 := by
  decide +kernel

theorem cifarAdamWRLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part1 = some 329 := by
  decide +kernel

theorem cifarAdamWRLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part2 = some 467 := by
  decide +kernel

theorem cifarAdamWRLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part3 = some 585 := by
  decide +kernel

theorem cifarAdamWRLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamWRLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part5 = some 841 := by
  decide +kernel

theorem cifarAdamWRLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part6 = some 969 := by
  decide +kernel

theorem cifarAdamWRLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part7 = some 1097 := by
  decide +kernel

theorem cifarAdamWRLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part8 = some 1225 := by
  decide +kernel

theorem cifarAdamWRLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWRLower_target1 :
    queryNat cifarAdamWRLower 100000000000 = some 231 := by
  simp only [queryNat, cifarAdamWRLower, queryWith,
    cifarAdamWRLower_part0_target1,
    cifarAdamWRLower_part1_target1,
    cifarAdamWRLower_part2_target1,
    cifarAdamWRLower_part3_target1,
    cifarAdamWRLower_part4_target1,
    cifarAdamWRLower_part5_target1,
    cifarAdamWRLower_part6_target1,
    cifarAdamWRLower_part7_target1,
    cifarAdamWRLower_part8_target1,
    cifarAdamWRLower_part9_target1]
  decide +kernel

theorem cifarAdamWRLower_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part0 = some 259 := by
  decide +kernel

theorem cifarAdamWRLower_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part1 = some 397 := by
  decide +kernel

theorem cifarAdamWRLower_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part2 = none := by
  decide +kernel

theorem cifarAdamWRLower_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part3 = some 675 := by
  decide +kernel

theorem cifarAdamWRLower_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarAdamWRLower_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part5 = none := by
  decide +kernel

theorem cifarAdamWRLower_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part6 = none := by
  decide +kernel

theorem cifarAdamWRLower_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part7 = none := by
  decide +kernel

theorem cifarAdamWRLower_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part8 = some 1231 := by
  decide +kernel

theorem cifarAdamWRLower_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWRLower_target2 :
    queryNat cifarAdamWRLower 10000000000 = some 259 := by
  simp only [queryNat, cifarAdamWRLower, queryWith,
    cifarAdamWRLower_part0_target2,
    cifarAdamWRLower_part1_target2,
    cifarAdamWRLower_part2_target2,
    cifarAdamWRLower_part3_target2,
    cifarAdamWRLower_part4_target2,
    cifarAdamWRLower_part5_target2,
    cifarAdamWRLower_part6_target2,
    cifarAdamWRLower_part7_target2,
    cifarAdamWRLower_part8_target2,
    cifarAdamWRLower_part9_target2]
  decide +kernel

theorem cifarAdamWRLower_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part0 = none := by
  decide +kernel

theorem cifarAdamWRLower_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part1 = none := by
  decide +kernel

theorem cifarAdamWRLower_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part2 = none := by
  decide +kernel

theorem cifarAdamWRLower_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part3 = none := by
  decide +kernel

theorem cifarAdamWRLower_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part4 = some 729 := by
  decide +kernel

theorem cifarAdamWRLower_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part5 = none := by
  decide +kernel

theorem cifarAdamWRLower_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part6 = none := by
  decide +kernel

theorem cifarAdamWRLower_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part7 = none := by
  decide +kernel

theorem cifarAdamWRLower_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part8 = some 1341 := by
  decide +kernel

theorem cifarAdamWRLower_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarAdamWRLower_target3 :
    queryNat cifarAdamWRLower 1000000000 = some 729 := by
  simp only [queryNat, cifarAdamWRLower, queryWith,
    cifarAdamWRLower_part0_target3,
    cifarAdamWRLower_part1_target3,
    cifarAdamWRLower_part2_target3,
    cifarAdamWRLower_part3_target3,
    cifarAdamWRLower_part4_target3,
    cifarAdamWRLower_part5_target3,
    cifarAdamWRLower_part6_target3,
    cifarAdamWRLower_part7_target3,
    cifarAdamWRLower_part8_target3,
    cifarAdamWRLower_part9_target3]
  decide +kernel

theorem cifarAdamWRLower_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part0 = none := by
  decide +kernel

theorem cifarAdamWRLower_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part1 = none := by
  decide +kernel

theorem cifarAdamWRLower_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part2 = none := by
  decide +kernel

theorem cifarAdamWRLower_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part3 = none := by
  decide +kernel

theorem cifarAdamWRLower_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part4 = none := by
  decide +kernel

theorem cifarAdamWRLower_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part5 = none := by
  decide +kernel

theorem cifarAdamWRLower_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part6 = none := by
  decide +kernel

theorem cifarAdamWRLower_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part7 = none := by
  decide +kernel

theorem cifarAdamWRLower_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part8 = none := by
  decide +kernel

theorem cifarAdamWRLower_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRLower_part9 = none := by
  decide +kernel

theorem cifarAdamWRLower_target4 :
    queryNat cifarAdamWRLower 100000000 = none := by
  simp only [queryNat, cifarAdamWRLower, queryWith,
    cifarAdamWRLower_part0_target4,
    cifarAdamWRLower_part1_target4,
    cifarAdamWRLower_part2_target4,
    cifarAdamWRLower_part3_target4,
    cifarAdamWRLower_part4_target4,
    cifarAdamWRLower_part5_target4,
    cifarAdamWRLower_part6_target4,
    cifarAdamWRLower_part7_target4,
    cifarAdamWRLower_part8_target4,
    cifarAdamWRLower_part9_target4]
  decide +kernel

theorem cifarAdamWRUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part0 = some 210 := by
  decide +kernel

theorem cifarAdamWRUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part1 = some 338 := by
  decide +kernel

theorem cifarAdamWRUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part2 = some 466 := by
  decide +kernel

theorem cifarAdamWRUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part3 = some 594 := by
  decide +kernel

theorem cifarAdamWRUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part4 = some 734 := by
  decide +kernel

theorem cifarAdamWRUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part5 = some 864 := by
  decide +kernel

theorem cifarAdamWRUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part6 = some 992 := by
  decide +kernel

theorem cifarAdamWRUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part7 = some 1120 := by
  decide +kernel

theorem cifarAdamWRUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part8 = some 1248 := by
  decide +kernel

theorem cifarAdamWRUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part9 = some 216 := by
  decide +kernel

theorem cifarAdamWRUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part10 = some 310 := by
  decide +kernel

theorem cifarAdamWRUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part11 = some 438 := by
  decide +kernel

theorem cifarAdamWRUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part12 = some 566 := by
  decide +kernel

theorem cifarAdamWRUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part13 = some 694 := by
  decide +kernel

theorem cifarAdamWRUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part14 = some 822 := by
  decide +kernel

theorem cifarAdamWRUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part15 = some 950 := by
  decide +kernel

theorem cifarAdamWRUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part16 = some 1078 := by
  decide +kernel

theorem cifarAdamWRUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part17 = some 1206 := by
  decide +kernel

theorem cifarAdamWRUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarAdamWRUpper_part18 = some 1334 := by
  decide +kernel

theorem cifarAdamWRUpper_target0 :
    queryNat cifarAdamWRUpper 1000000000000 = some 210 := by
  simp only [queryNat, cifarAdamWRUpper, queryWith,
    cifarAdamWRUpper_part0_target0,
    cifarAdamWRUpper_part1_target0,
    cifarAdamWRUpper_part2_target0,
    cifarAdamWRUpper_part3_target0,
    cifarAdamWRUpper_part4_target0,
    cifarAdamWRUpper_part5_target0,
    cifarAdamWRUpper_part6_target0,
    cifarAdamWRUpper_part7_target0,
    cifarAdamWRUpper_part8_target0,
    cifarAdamWRUpper_part9_target0,
    cifarAdamWRUpper_part10_target0,
    cifarAdamWRUpper_part11_target0,
    cifarAdamWRUpper_part12_target0,
    cifarAdamWRUpper_part13_target0,
    cifarAdamWRUpper_part14_target0,
    cifarAdamWRUpper_part15_target0,
    cifarAdamWRUpper_part16_target0,
    cifarAdamWRUpper_part17_target0,
    cifarAdamWRUpper_part18_target0]
  decide +kernel

theorem cifarAdamWRUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part0 = some 246 := by
  decide +kernel

theorem cifarAdamWRUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part1 = some 346 := by
  decide +kernel

theorem cifarAdamWRUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part2 = some 502 := by
  decide +kernel

theorem cifarAdamWRUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part3 = some 594 := by
  decide +kernel

theorem cifarAdamWRUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part4 = some 734 := by
  decide +kernel

theorem cifarAdamWRUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part5 = some 864 := by
  decide +kernel

theorem cifarAdamWRUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part6 = some 992 := by
  decide +kernel

theorem cifarAdamWRUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part7 = some 1120 := by
  decide +kernel

theorem cifarAdamWRUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part8 = some 1248 := by
  decide +kernel

theorem cifarAdamWRUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part9 = some 256 := by
  decide +kernel

theorem cifarAdamWRUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part10 = some 356 := by
  decide +kernel

theorem cifarAdamWRUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part11 = some 520 := by
  decide +kernel

theorem cifarAdamWRUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part12 = some 566 := by
  decide +kernel

theorem cifarAdamWRUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part13 = some 694 := by
  decide +kernel

theorem cifarAdamWRUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part14 = some 822 := by
  decide +kernel

theorem cifarAdamWRUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part15 = some 950 := by
  decide +kernel

theorem cifarAdamWRUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part16 = some 1078 := by
  decide +kernel

theorem cifarAdamWRUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part17 = some 1206 := by
  decide +kernel

theorem cifarAdamWRUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarAdamWRUpper_part18 = some 1334 := by
  decide +kernel

theorem cifarAdamWRUpper_target1 :
    queryNat cifarAdamWRUpper 100000000000 = some 246 := by
  simp only [queryNat, cifarAdamWRUpper, queryWith,
    cifarAdamWRUpper_part0_target1,
    cifarAdamWRUpper_part1_target1,
    cifarAdamWRUpper_part2_target1,
    cifarAdamWRUpper_part3_target1,
    cifarAdamWRUpper_part4_target1,
    cifarAdamWRUpper_part5_target1,
    cifarAdamWRUpper_part6_target1,
    cifarAdamWRUpper_part7_target1,
    cifarAdamWRUpper_part8_target1,
    cifarAdamWRUpper_part9_target1,
    cifarAdamWRUpper_part10_target1,
    cifarAdamWRUpper_part11_target1,
    cifarAdamWRUpper_part12_target1,
    cifarAdamWRUpper_part13_target1,
    cifarAdamWRUpper_part14_target1,
    cifarAdamWRUpper_part15_target1,
    cifarAdamWRUpper_part16_target1,
    cifarAdamWRUpper_part17_target1,
    cifarAdamWRUpper_part18_target1]
  decide +kernel

theorem cifarAdamWRUpper_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part0 = some 272 := by
  decide +kernel

theorem cifarAdamWRUpper_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part1 = some 412 := by
  decide +kernel

theorem cifarAdamWRUpper_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part3 = some 692 := by
  decide +kernel

theorem cifarAdamWRUpper_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part4 = some 734 := by
  decide +kernel

theorem cifarAdamWRUpper_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part7 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part8 = some 1252 := by
  decide +kernel

theorem cifarAdamWRUpper_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part9 = some 1390 := by
  decide +kernel

theorem cifarAdamWRUpper_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part10 = some 416 := by
  decide +kernel

theorem cifarAdamWRUpper_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part12_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part13_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part13 = some 712 := by
  decide +kernel

theorem cifarAdamWRUpper_part14_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part15_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part16_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part17_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part17 = some 1262 := by
  decide +kernel

theorem cifarAdamWRUpper_part18_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarAdamWRUpper_part18 = some 1334 := by
  decide +kernel

theorem cifarAdamWRUpper_target2 :
    queryNat cifarAdamWRUpper 10000000000 = some 272 := by
  simp only [queryNat, cifarAdamWRUpper, queryWith,
    cifarAdamWRUpper_part0_target2,
    cifarAdamWRUpper_part1_target2,
    cifarAdamWRUpper_part2_target2,
    cifarAdamWRUpper_part3_target2,
    cifarAdamWRUpper_part4_target2,
    cifarAdamWRUpper_part5_target2,
    cifarAdamWRUpper_part6_target2,
    cifarAdamWRUpper_part7_target2,
    cifarAdamWRUpper_part8_target2,
    cifarAdamWRUpper_part9_target2,
    cifarAdamWRUpper_part10_target2,
    cifarAdamWRUpper_part11_target2,
    cifarAdamWRUpper_part12_target2,
    cifarAdamWRUpper_part13_target2,
    cifarAdamWRUpper_part14_target2,
    cifarAdamWRUpper_part15_target2,
    cifarAdamWRUpper_part16_target2,
    cifarAdamWRUpper_part17_target2,
    cifarAdamWRUpper_part18_target2]
  decide +kernel

theorem cifarAdamWRUpper_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part0 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part1 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part3 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part4 = some 746 := by
  decide +kernel

theorem cifarAdamWRUpper_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part7 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part8 = some 1356 := by
  decide +kernel

theorem cifarAdamWRUpper_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part9 = some 1390 := by
  decide +kernel

theorem cifarAdamWRUpper_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part10 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part12_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part13_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part13 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part14_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part15_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part16_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part17_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part17 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part18_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarAdamWRUpper_part18 = some 1366 := by
  decide +kernel

theorem cifarAdamWRUpper_target3 :
    queryNat cifarAdamWRUpper 1000000000 = some 746 := by
  simp only [queryNat, cifarAdamWRUpper, queryWith,
    cifarAdamWRUpper_part0_target3,
    cifarAdamWRUpper_part1_target3,
    cifarAdamWRUpper_part2_target3,
    cifarAdamWRUpper_part3_target3,
    cifarAdamWRUpper_part4_target3,
    cifarAdamWRUpper_part5_target3,
    cifarAdamWRUpper_part6_target3,
    cifarAdamWRUpper_part7_target3,
    cifarAdamWRUpper_part8_target3,
    cifarAdamWRUpper_part9_target3,
    cifarAdamWRUpper_part10_target3,
    cifarAdamWRUpper_part11_target3,
    cifarAdamWRUpper_part12_target3,
    cifarAdamWRUpper_part13_target3,
    cifarAdamWRUpper_part14_target3,
    cifarAdamWRUpper_part15_target3,
    cifarAdamWRUpper_part16_target3,
    cifarAdamWRUpper_part17_target3,
    cifarAdamWRUpper_part18_target3]
  decide +kernel

theorem cifarAdamWRUpper_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part0 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part1 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part2 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part3 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part4 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part5 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part6 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part7 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part8 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part9 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part10 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part11 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part12_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part12 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part13_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part13 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part14_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part14 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part15_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part15 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part16_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part16 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part17_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part17 = none := by
  decide +kernel

theorem cifarAdamWRUpper_part18_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarAdamWRUpper_part18 = none := by
  decide +kernel

theorem cifarAdamWRUpper_target4 :
    queryNat cifarAdamWRUpper 100000000 = none := by
  simp only [queryNat, cifarAdamWRUpper, queryWith,
    cifarAdamWRUpper_part0_target4,
    cifarAdamWRUpper_part1_target4,
    cifarAdamWRUpper_part2_target4,
    cifarAdamWRUpper_part3_target4,
    cifarAdamWRUpper_part4_target4,
    cifarAdamWRUpper_part5_target4,
    cifarAdamWRUpper_part6_target4,
    cifarAdamWRUpper_part7_target4,
    cifarAdamWRUpper_part8_target4,
    cifarAdamWRUpper_part9_target4,
    cifarAdamWRUpper_part10_target4,
    cifarAdamWRUpper_part11_target4,
    cifarAdamWRUpper_part12_target4,
    cifarAdamWRUpper_part13_target4,
    cifarAdamWRUpper_part14_target4,
    cifarAdamWRUpper_part15_target4,
    cifarAdamWRUpper_part16_target4,
    cifarAdamWRUpper_part17_target4,
    cifarAdamWRUpper_part18_target4]
  decide +kernel

theorem cifarSGDWLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part0 = some 201 := by
  decide +kernel

theorem cifarSGDWLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part1 = some 329 := by
  decide +kernel

theorem cifarSGDWLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part2 = some 457 := by
  decide +kernel

theorem cifarSGDWLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part3 = some 585 := by
  decide +kernel

theorem cifarSGDWLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part4 = some 713 := by
  decide +kernel

theorem cifarSGDWLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part5 = some 841 := by
  decide +kernel

theorem cifarSGDWLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part6 = some 969 := by
  decide +kernel

theorem cifarSGDWLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part7 = some 1097 := by
  decide +kernel

theorem cifarSGDWLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part8 = some 1225 := by
  decide +kernel

theorem cifarSGDWLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarSGDWLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarSGDWLower_target0 :
    queryNat cifarSGDWLower 1000000000000 = some 201 := by
  simp only [queryNat, cifarSGDWLower, queryWith,
    cifarSGDWLower_part0_target0,
    cifarSGDWLower_part1_target0,
    cifarSGDWLower_part2_target0,
    cifarSGDWLower_part3_target0,
    cifarSGDWLower_part4_target0,
    cifarSGDWLower_part5_target0,
    cifarSGDWLower_part6_target0,
    cifarSGDWLower_part7_target0,
    cifarSGDWLower_part8_target0,
    cifarSGDWLower_part9_target0,
    cifarSGDWLower_part10_target0,
    cifarSGDWLower_part11_target0]
  decide +kernel

theorem cifarSGDWLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part0 = some 231 := by
  decide +kernel

theorem cifarSGDWLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part1 = some 329 := by
  decide +kernel

theorem cifarSGDWLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part2 = some 457 := by
  decide +kernel

theorem cifarSGDWLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part3 = some 585 := by
  decide +kernel

theorem cifarSGDWLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part4 = some 713 := by
  decide +kernel

theorem cifarSGDWLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part5 = some 841 := by
  decide +kernel

theorem cifarSGDWLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part6 = some 969 := by
  decide +kernel

theorem cifarSGDWLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part7 = some 1097 := by
  decide +kernel

theorem cifarSGDWLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part8 = some 1225 := by
  decide +kernel

theorem cifarSGDWLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarSGDWLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarSGDWLower_target1 :
    queryNat cifarSGDWLower 100000000000 = some 231 := by
  simp only [queryNat, cifarSGDWLower, queryWith,
    cifarSGDWLower_part0_target1,
    cifarSGDWLower_part1_target1,
    cifarSGDWLower_part2_target1,
    cifarSGDWLower_part3_target1,
    cifarSGDWLower_part4_target1,
    cifarSGDWLower_part5_target1,
    cifarSGDWLower_part6_target1,
    cifarSGDWLower_part7_target1,
    cifarSGDWLower_part8_target1,
    cifarSGDWLower_part9_target1,
    cifarSGDWLower_part10_target1,
    cifarSGDWLower_part11_target1]
  decide +kernel

theorem cifarSGDWLower_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part0 = some 265 := by
  decide +kernel

theorem cifarSGDWLower_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part1 = some 431 := by
  decide +kernel

theorem cifarSGDWLower_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part2 = none := by
  decide +kernel

theorem cifarSGDWLower_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part3 = none := by
  decide +kernel

theorem cifarSGDWLower_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part4 = some 755 := by
  decide +kernel

theorem cifarSGDWLower_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part5 = none := by
  decide +kernel

theorem cifarSGDWLower_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part6 = none := by
  decide +kernel

theorem cifarSGDWLower_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part7 = none := by
  decide +kernel

theorem cifarSGDWLower_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part8 = some 1243 := by
  decide +kernel

theorem cifarSGDWLower_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWLower_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarSGDWLower_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarSGDWLower_target2 :
    queryNat cifarSGDWLower 10000000000 = some 265 := by
  simp only [queryNat, cifarSGDWLower, queryWith,
    cifarSGDWLower_part0_target2,
    cifarSGDWLower_part1_target2,
    cifarSGDWLower_part2_target2,
    cifarSGDWLower_part3_target2,
    cifarSGDWLower_part4_target2,
    cifarSGDWLower_part5_target2,
    cifarSGDWLower_part6_target2,
    cifarSGDWLower_part7_target2,
    cifarSGDWLower_part8_target2,
    cifarSGDWLower_part9_target2,
    cifarSGDWLower_part10_target2,
    cifarSGDWLower_part11_target2]
  decide +kernel

theorem cifarSGDWLower_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part0 = none := by
  decide +kernel

theorem cifarSGDWLower_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part1 = none := by
  decide +kernel

theorem cifarSGDWLower_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part2 = none := by
  decide +kernel

theorem cifarSGDWLower_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part3 = none := by
  decide +kernel

theorem cifarSGDWLower_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part4 = some 755 := by
  decide +kernel

theorem cifarSGDWLower_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part5 = none := by
  decide +kernel

theorem cifarSGDWLower_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part6 = none := by
  decide +kernel

theorem cifarSGDWLower_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part7 = none := by
  decide +kernel

theorem cifarSGDWLower_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part8 = none := by
  decide +kernel

theorem cifarSGDWLower_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part9 = some 1431 := by
  decide +kernel

theorem cifarSGDWLower_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part10 = some 1481 := by
  decide +kernel

theorem cifarSGDWLower_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWLower_part11 = some 1609 := by
  decide +kernel

theorem cifarSGDWLower_target3 :
    queryNat cifarSGDWLower 1000000000 = some 755 := by
  simp only [queryNat, cifarSGDWLower, queryWith,
    cifarSGDWLower_part0_target3,
    cifarSGDWLower_part1_target3,
    cifarSGDWLower_part2_target3,
    cifarSGDWLower_part3_target3,
    cifarSGDWLower_part4_target3,
    cifarSGDWLower_part5_target3,
    cifarSGDWLower_part6_target3,
    cifarSGDWLower_part7_target3,
    cifarSGDWLower_part8_target3,
    cifarSGDWLower_part9_target3,
    cifarSGDWLower_part10_target3,
    cifarSGDWLower_part11_target3]
  decide +kernel

theorem cifarSGDWLower_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part0 = none := by
  decide +kernel

theorem cifarSGDWLower_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part1 = none := by
  decide +kernel

theorem cifarSGDWLower_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part2 = none := by
  decide +kernel

theorem cifarSGDWLower_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part3 = none := by
  decide +kernel

theorem cifarSGDWLower_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part4 = none := by
  decide +kernel

theorem cifarSGDWLower_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part5 = none := by
  decide +kernel

theorem cifarSGDWLower_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part6 = none := by
  decide +kernel

theorem cifarSGDWLower_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part7 = none := by
  decide +kernel

theorem cifarSGDWLower_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part8 = none := by
  decide +kernel

theorem cifarSGDWLower_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part9 = none := by
  decide +kernel

theorem cifarSGDWLower_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part10 = none := by
  decide +kernel

theorem cifarSGDWLower_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWLower_part11 = none := by
  decide +kernel

theorem cifarSGDWLower_target4 :
    queryNat cifarSGDWLower 100000000 = none := by
  simp only [queryNat, cifarSGDWLower, queryWith,
    cifarSGDWLower_part0_target4,
    cifarSGDWLower_part1_target4,
    cifarSGDWLower_part2_target4,
    cifarSGDWLower_part3_target4,
    cifarSGDWLower_part4_target4,
    cifarSGDWLower_part5_target4,
    cifarSGDWLower_part6_target4,
    cifarSGDWLower_part7_target4,
    cifarSGDWLower_part8_target4,
    cifarSGDWLower_part9_target4,
    cifarSGDWLower_part10_target4,
    cifarSGDWLower_part11_target4]
  decide +kernel

theorem cifarSGDWUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part0 = some 238 := by
  decide +kernel

theorem cifarSGDWUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part1 = some 408 := by
  decide +kernel

theorem cifarSGDWUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part2 = some 548 := by
  decide +kernel

theorem cifarSGDWUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part3 = some 696 := by
  decide +kernel

theorem cifarSGDWUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part4 = some 836 := by
  decide +kernel

theorem cifarSGDWUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part5 = some 964 := by
  decide +kernel

theorem cifarSGDWUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part6 = some 1092 := by
  decide +kernel

theorem cifarSGDWUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part7 = some 1222 := by
  decide +kernel

theorem cifarSGDWUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part8 = some 1372 := by
  decide +kernel

theorem cifarSGDWUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part9 = some 1500 := by
  decide +kernel

theorem cifarSGDWUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part10 = some 216 := by
  decide +kernel

theorem cifarSGDWUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part11 = some 312 := by
  decide +kernel

theorem cifarSGDWUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part12 = some 440 := by
  decide +kernel

theorem cifarSGDWUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part13 = some 568 := by
  decide +kernel

theorem cifarSGDWUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part14 = some 696 := by
  decide +kernel

theorem cifarSGDWUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part15 = some 824 := by
  decide +kernel

theorem cifarSGDWUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part16 = some 952 := by
  decide +kernel

theorem cifarSGDWUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part17 = some 1080 := by
  decide +kernel

theorem cifarSGDWUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part18 = some 1208 := by
  decide +kernel

theorem cifarSGDWUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part19 = some 1336 := by
  decide +kernel

theorem cifarSGDWUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part20 = some 1464 := by
  decide +kernel

theorem cifarSGDWUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWUpper_part21 = some 1592 := by
  decide +kernel

theorem cifarSGDWUpper_target0 :
    queryNat cifarSGDWUpper 1000000000000 = some 216 := by
  simp only [queryNat, cifarSGDWUpper, queryWith,
    cifarSGDWUpper_part0_target0,
    cifarSGDWUpper_part1_target0,
    cifarSGDWUpper_part2_target0,
    cifarSGDWUpper_part3_target0,
    cifarSGDWUpper_part4_target0,
    cifarSGDWUpper_part5_target0,
    cifarSGDWUpper_part6_target0,
    cifarSGDWUpper_part7_target0,
    cifarSGDWUpper_part8_target0,
    cifarSGDWUpper_part9_target0,
    cifarSGDWUpper_part10_target0,
    cifarSGDWUpper_part11_target0,
    cifarSGDWUpper_part12_target0,
    cifarSGDWUpper_part13_target0,
    cifarSGDWUpper_part14_target0,
    cifarSGDWUpper_part15_target0,
    cifarSGDWUpper_part16_target0,
    cifarSGDWUpper_part17_target0,
    cifarSGDWUpper_part18_target0,
    cifarSGDWUpper_part19_target0,
    cifarSGDWUpper_part20_target0,
    cifarSGDWUpper_part21_target0]
  decide +kernel

theorem cifarSGDWUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part0 = some 316 := by
  decide +kernel

theorem cifarSGDWUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part1 = some 408 := by
  decide +kernel

theorem cifarSGDWUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part2 = some 548 := by
  decide +kernel

theorem cifarSGDWUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part3 = some 696 := by
  decide +kernel

theorem cifarSGDWUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part4 = some 836 := by
  decide +kernel

theorem cifarSGDWUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part5 = some 964 := by
  decide +kernel

theorem cifarSGDWUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part6 = some 1092 := by
  decide +kernel

theorem cifarSGDWUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part7 = some 1222 := by
  decide +kernel

theorem cifarSGDWUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part8 = some 1372 := by
  decide +kernel

theorem cifarSGDWUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part9 = some 1500 := by
  decide +kernel

theorem cifarSGDWUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part10 = some 1628 := by
  decide +kernel

theorem cifarSGDWUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part11 = some 356 := by
  decide +kernel

theorem cifarSGDWUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part12 = some 456 := by
  decide +kernel

theorem cifarSGDWUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part13 = some 568 := by
  decide +kernel

theorem cifarSGDWUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part14 = some 696 := by
  decide +kernel

theorem cifarSGDWUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part15 = some 824 := by
  decide +kernel

theorem cifarSGDWUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part16 = some 952 := by
  decide +kernel

theorem cifarSGDWUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part17 = some 1080 := by
  decide +kernel

theorem cifarSGDWUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part18 = some 1208 := by
  decide +kernel

theorem cifarSGDWUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part19 = some 1336 := by
  decide +kernel

theorem cifarSGDWUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part20 = some 1464 := by
  decide +kernel

theorem cifarSGDWUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWUpper_part21 = some 1592 := by
  decide +kernel

theorem cifarSGDWUpper_target1 :
    queryNat cifarSGDWUpper 100000000000 = some 316 := by
  simp only [queryNat, cifarSGDWUpper, queryWith,
    cifarSGDWUpper_part0_target1,
    cifarSGDWUpper_part1_target1,
    cifarSGDWUpper_part2_target1,
    cifarSGDWUpper_part3_target1,
    cifarSGDWUpper_part4_target1,
    cifarSGDWUpper_part5_target1,
    cifarSGDWUpper_part6_target1,
    cifarSGDWUpper_part7_target1,
    cifarSGDWUpper_part8_target1,
    cifarSGDWUpper_part9_target1,
    cifarSGDWUpper_part10_target1,
    cifarSGDWUpper_part11_target1,
    cifarSGDWUpper_part12_target1,
    cifarSGDWUpper_part13_target1,
    cifarSGDWUpper_part14_target1,
    cifarSGDWUpper_part15_target1,
    cifarSGDWUpper_part16_target1,
    cifarSGDWUpper_part17_target1,
    cifarSGDWUpper_part18_target1,
    cifarSGDWUpper_part19_target1,
    cifarSGDWUpper_part20_target1,
    cifarSGDWUpper_part21_target1]
  decide +kernel

theorem cifarSGDWUpper_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part0 = none := by
  decide +kernel

theorem cifarSGDWUpper_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part1 = none := by
  decide +kernel

theorem cifarSGDWUpper_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWUpper_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part3 = none := by
  decide +kernel

theorem cifarSGDWUpper_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part4 = none := by
  decide +kernel

theorem cifarSGDWUpper_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWUpper_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWUpper_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part7 = some 1290 := by
  decide +kernel

theorem cifarSGDWUpper_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part8 = some 1372 := by
  decide +kernel

theorem cifarSGDWUpper_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part9 = some 1500 := by
  decide +kernel

theorem cifarSGDWUpper_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part10 = some 1628 := by
  decide +kernel

theorem cifarSGDWUpper_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part11 = none := by
  decide +kernel

theorem cifarSGDWUpper_part12_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWUpper_part13_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part13 = none := by
  decide +kernel

theorem cifarSGDWUpper_part14_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWUpper_part15_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWUpper_part16_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWUpper_part17_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part17 = none := by
  decide +kernel

theorem cifarSGDWUpper_part18_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part18 = some 1300 := by
  decide +kernel

theorem cifarSGDWUpper_part19_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part19 = some 1336 := by
  decide +kernel

theorem cifarSGDWUpper_part20_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part20 = some 1464 := by
  decide +kernel

theorem cifarSGDWUpper_part21_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWUpper_part21 = some 1592 := by
  decide +kernel

theorem cifarSGDWUpper_target2 :
    queryNat cifarSGDWUpper 10000000000 = some 1290 := by
  simp only [queryNat, cifarSGDWUpper, queryWith,
    cifarSGDWUpper_part0_target2,
    cifarSGDWUpper_part1_target2,
    cifarSGDWUpper_part2_target2,
    cifarSGDWUpper_part3_target2,
    cifarSGDWUpper_part4_target2,
    cifarSGDWUpper_part5_target2,
    cifarSGDWUpper_part6_target2,
    cifarSGDWUpper_part7_target2,
    cifarSGDWUpper_part8_target2,
    cifarSGDWUpper_part9_target2,
    cifarSGDWUpper_part10_target2,
    cifarSGDWUpper_part11_target2,
    cifarSGDWUpper_part12_target2,
    cifarSGDWUpper_part13_target2,
    cifarSGDWUpper_part14_target2,
    cifarSGDWUpper_part15_target2,
    cifarSGDWUpper_part16_target2,
    cifarSGDWUpper_part17_target2,
    cifarSGDWUpper_part18_target2,
    cifarSGDWUpper_part19_target2,
    cifarSGDWUpper_part20_target2,
    cifarSGDWUpper_part21_target2]
  decide +kernel

theorem cifarSGDWUpper_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part0 = none := by
  decide +kernel

theorem cifarSGDWUpper_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part1 = none := by
  decide +kernel

theorem cifarSGDWUpper_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWUpper_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part3 = none := by
  decide +kernel

theorem cifarSGDWUpper_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part4 = none := by
  decide +kernel

theorem cifarSGDWUpper_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWUpper_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWUpper_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part7 = none := by
  decide +kernel

theorem cifarSGDWUpper_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part8 = some 1448 := by
  decide +kernel

theorem cifarSGDWUpper_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part9 = some 1500 := by
  decide +kernel

theorem cifarSGDWUpper_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part10 = some 1628 := by
  decide +kernel

theorem cifarSGDWUpper_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part11 = none := by
  decide +kernel

theorem cifarSGDWUpper_part12_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWUpper_part13_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part13 = none := by
  decide +kernel

theorem cifarSGDWUpper_part14_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWUpper_part15_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWUpper_part16_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWUpper_part17_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part17 = none := by
  decide +kernel

theorem cifarSGDWUpper_part18_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part18 = none := by
  decide +kernel

theorem cifarSGDWUpper_part19_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part19 = some 1458 := by
  decide +kernel

theorem cifarSGDWUpper_part20_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part20 = some 1464 := by
  decide +kernel

theorem cifarSGDWUpper_part21_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWUpper_part21 = some 1592 := by
  decide +kernel

theorem cifarSGDWUpper_target3 :
    queryNat cifarSGDWUpper 1000000000 = some 1448 := by
  simp only [queryNat, cifarSGDWUpper, queryWith,
    cifarSGDWUpper_part0_target3,
    cifarSGDWUpper_part1_target3,
    cifarSGDWUpper_part2_target3,
    cifarSGDWUpper_part3_target3,
    cifarSGDWUpper_part4_target3,
    cifarSGDWUpper_part5_target3,
    cifarSGDWUpper_part6_target3,
    cifarSGDWUpper_part7_target3,
    cifarSGDWUpper_part8_target3,
    cifarSGDWUpper_part9_target3,
    cifarSGDWUpper_part10_target3,
    cifarSGDWUpper_part11_target3,
    cifarSGDWUpper_part12_target3,
    cifarSGDWUpper_part13_target3,
    cifarSGDWUpper_part14_target3,
    cifarSGDWUpper_part15_target3,
    cifarSGDWUpper_part16_target3,
    cifarSGDWUpper_part17_target3,
    cifarSGDWUpper_part18_target3,
    cifarSGDWUpper_part19_target3,
    cifarSGDWUpper_part20_target3,
    cifarSGDWUpper_part21_target3]
  decide +kernel

theorem cifarSGDWUpper_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part0 = none := by
  decide +kernel

theorem cifarSGDWUpper_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part1 = none := by
  decide +kernel

theorem cifarSGDWUpper_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWUpper_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part3 = none := by
  decide +kernel

theorem cifarSGDWUpper_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part4 = none := by
  decide +kernel

theorem cifarSGDWUpper_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWUpper_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWUpper_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part7 = none := by
  decide +kernel

theorem cifarSGDWUpper_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part8 = none := by
  decide +kernel

theorem cifarSGDWUpper_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part9 = none := by
  decide +kernel

theorem cifarSGDWUpper_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part10 = none := by
  decide +kernel

theorem cifarSGDWUpper_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part11 = none := by
  decide +kernel

theorem cifarSGDWUpper_part12_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWUpper_part13_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part13 = none := by
  decide +kernel

theorem cifarSGDWUpper_part14_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWUpper_part15_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWUpper_part16_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWUpper_part17_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part17 = none := by
  decide +kernel

theorem cifarSGDWUpper_part18_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part18 = none := by
  decide +kernel

theorem cifarSGDWUpper_part19_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part19 = none := by
  decide +kernel

theorem cifarSGDWUpper_part20_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part20 = none := by
  decide +kernel

theorem cifarSGDWUpper_part21_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWUpper_part21 = none := by
  decide +kernel

theorem cifarSGDWUpper_target4 :
    queryNat cifarSGDWUpper 100000000 = none := by
  simp only [queryNat, cifarSGDWUpper, queryWith,
    cifarSGDWUpper_part0_target4,
    cifarSGDWUpper_part1_target4,
    cifarSGDWUpper_part2_target4,
    cifarSGDWUpper_part3_target4,
    cifarSGDWUpper_part4_target4,
    cifarSGDWUpper_part5_target4,
    cifarSGDWUpper_part6_target4,
    cifarSGDWUpper_part7_target4,
    cifarSGDWUpper_part8_target4,
    cifarSGDWUpper_part9_target4,
    cifarSGDWUpper_part10_target4,
    cifarSGDWUpper_part11_target4,
    cifarSGDWUpper_part12_target4,
    cifarSGDWUpper_part13_target4,
    cifarSGDWUpper_part14_target4,
    cifarSGDWUpper_part15_target4,
    cifarSGDWUpper_part16_target4,
    cifarSGDWUpper_part17_target4,
    cifarSGDWUpper_part18_target4,
    cifarSGDWUpper_part19_target4,
    cifarSGDWUpper_part20_target4,
    cifarSGDWUpper_part21_target4]
  decide +kernel

theorem cifarSGDWRLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part0 = some 201 := by
  decide +kernel

theorem cifarSGDWRLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part1 = some 329 := by
  decide +kernel

theorem cifarSGDWRLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part2 = some 457 := by
  decide +kernel

theorem cifarSGDWRLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part3 = some 585 := by
  decide +kernel

theorem cifarSGDWRLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarSGDWRLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part5 = some 841 := by
  decide +kernel

theorem cifarSGDWRLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part6 = some 969 := by
  decide +kernel

theorem cifarSGDWRLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part7 = some 1097 := by
  decide +kernel

theorem cifarSGDWRLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part8 = some 1225 := by
  decide +kernel

theorem cifarSGDWRLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWRLower_target0 :
    queryNat cifarSGDWRLower 1000000000000 = some 201 := by
  simp only [queryNat, cifarSGDWRLower, queryWith,
    cifarSGDWRLower_part0_target0,
    cifarSGDWRLower_part1_target0,
    cifarSGDWRLower_part2_target0,
    cifarSGDWRLower_part3_target0,
    cifarSGDWRLower_part4_target0,
    cifarSGDWRLower_part5_target0,
    cifarSGDWRLower_part6_target0,
    cifarSGDWRLower_part7_target0,
    cifarSGDWRLower_part8_target0,
    cifarSGDWRLower_part9_target0]
  decide +kernel

theorem cifarSGDWRLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part0 = some 243 := by
  decide +kernel

theorem cifarSGDWRLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part1 = some 357 := by
  decide +kernel

theorem cifarSGDWRLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part2 = some 555 := by
  decide +kernel

theorem cifarSGDWRLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part3 = some 585 := by
  decide +kernel

theorem cifarSGDWRLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarSGDWRLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part5 = some 841 := by
  decide +kernel

theorem cifarSGDWRLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part6 = some 969 := by
  decide +kernel

theorem cifarSGDWRLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part7 = some 1097 := by
  decide +kernel

theorem cifarSGDWRLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part8 = some 1225 := by
  decide +kernel

theorem cifarSGDWRLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWRLower_target1 :
    queryNat cifarSGDWRLower 100000000000 = some 243 := by
  simp only [queryNat, cifarSGDWRLower, queryWith,
    cifarSGDWRLower_part0_target1,
    cifarSGDWRLower_part1_target1,
    cifarSGDWRLower_part2_target1,
    cifarSGDWRLower_part3_target1,
    cifarSGDWRLower_part4_target1,
    cifarSGDWRLower_part5_target1,
    cifarSGDWRLower_part6_target1,
    cifarSGDWRLower_part7_target1,
    cifarSGDWRLower_part8_target1,
    cifarSGDWRLower_part9_target1]
  decide +kernel

theorem cifarSGDWRLower_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part0 = some 261 := by
  decide +kernel

theorem cifarSGDWRLower_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part1 = some 401 := by
  decide +kernel

theorem cifarSGDWRLower_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part2 = none := by
  decide +kernel

theorem cifarSGDWRLower_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part3 = some 685 := by
  decide +kernel

theorem cifarSGDWRLower_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part4 = some 713 := by
  decide +kernel

theorem cifarSGDWRLower_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part5 = none := by
  decide +kernel

theorem cifarSGDWRLower_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part6 = none := by
  decide +kernel

theorem cifarSGDWRLower_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part7 = none := by
  decide +kernel

theorem cifarSGDWRLower_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part8 = some 1251 := by
  decide +kernel

theorem cifarSGDWRLower_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWRLower_target2 :
    queryNat cifarSGDWRLower 10000000000 = some 261 := by
  simp only [queryNat, cifarSGDWRLower, queryWith,
    cifarSGDWRLower_part0_target2,
    cifarSGDWRLower_part1_target2,
    cifarSGDWRLower_part2_target2,
    cifarSGDWRLower_part3_target2,
    cifarSGDWRLower_part4_target2,
    cifarSGDWRLower_part5_target2,
    cifarSGDWRLower_part6_target2,
    cifarSGDWRLower_part7_target2,
    cifarSGDWRLower_part8_target2,
    cifarSGDWRLower_part9_target2]
  decide +kernel

theorem cifarSGDWRLower_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part0 = none := by
  decide +kernel

theorem cifarSGDWRLower_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part1 = none := by
  decide +kernel

theorem cifarSGDWRLower_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part2 = none := by
  decide +kernel

theorem cifarSGDWRLower_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part3 = none := by
  decide +kernel

theorem cifarSGDWRLower_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part4 = some 733 := by
  decide +kernel

theorem cifarSGDWRLower_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part5 = none := by
  decide +kernel

theorem cifarSGDWRLower_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part6 = none := by
  decide +kernel

theorem cifarSGDWRLower_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part7 = none := by
  decide +kernel

theorem cifarSGDWRLower_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part8 = some 1323 := by
  decide +kernel

theorem cifarSGDWRLower_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRLower_part9 = some 1353 := by
  decide +kernel

theorem cifarSGDWRLower_target3 :
    queryNat cifarSGDWRLower 1000000000 = some 733 := by
  simp only [queryNat, cifarSGDWRLower, queryWith,
    cifarSGDWRLower_part0_target3,
    cifarSGDWRLower_part1_target3,
    cifarSGDWRLower_part2_target3,
    cifarSGDWRLower_part3_target3,
    cifarSGDWRLower_part4_target3,
    cifarSGDWRLower_part5_target3,
    cifarSGDWRLower_part6_target3,
    cifarSGDWRLower_part7_target3,
    cifarSGDWRLower_part8_target3,
    cifarSGDWRLower_part9_target3]
  decide +kernel

theorem cifarSGDWRLower_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part0 = none := by
  decide +kernel

theorem cifarSGDWRLower_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part1 = none := by
  decide +kernel

theorem cifarSGDWRLower_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part2 = none := by
  decide +kernel

theorem cifarSGDWRLower_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part3 = none := by
  decide +kernel

theorem cifarSGDWRLower_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part4 = none := by
  decide +kernel

theorem cifarSGDWRLower_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part5 = none := by
  decide +kernel

theorem cifarSGDWRLower_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part6 = none := by
  decide +kernel

theorem cifarSGDWRLower_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part7 = none := by
  decide +kernel

theorem cifarSGDWRLower_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part8 = none := by
  decide +kernel

theorem cifarSGDWRLower_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRLower_part9 = none := by
  decide +kernel

theorem cifarSGDWRLower_target4 :
    queryNat cifarSGDWRLower 100000000 = none := by
  simp only [queryNat, cifarSGDWRLower, queryWith,
    cifarSGDWRLower_part0_target4,
    cifarSGDWRLower_part1_target4,
    cifarSGDWRLower_part2_target4,
    cifarSGDWRLower_part3_target4,
    cifarSGDWRLower_part4_target4,
    cifarSGDWRLower_part5_target4,
    cifarSGDWRLower_part6_target4,
    cifarSGDWRLower_part7_target4,
    cifarSGDWRLower_part8_target4,
    cifarSGDWRLower_part9_target4]
  decide +kernel

theorem cifarSGDWRUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part0 = some 208 := by
  decide +kernel

theorem cifarSGDWRUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part1 = some 336 := by
  decide +kernel

theorem cifarSGDWRUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part2 = some 464 := by
  decide +kernel

theorem cifarSGDWRUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part3 = some 592 := by
  decide +kernel

theorem cifarSGDWRUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part4 = some 720 := by
  decide +kernel

theorem cifarSGDWRUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part5 = some 848 := by
  decide +kernel

theorem cifarSGDWRUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part6 = some 976 := by
  decide +kernel

theorem cifarSGDWRUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part7 = some 1104 := by
  decide +kernel

theorem cifarSGDWRUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part8 = some 1232 := by
  decide +kernel

theorem cifarSGDWRUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part9 = some 216 := by
  decide +kernel

theorem cifarSGDWRUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part10 = some 280 := by
  decide +kernel

theorem cifarSGDWRUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part11 = some 408 := by
  decide +kernel

theorem cifarSGDWRUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part12 = some 536 := by
  decide +kernel

theorem cifarSGDWRUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part13 = some 664 := by
  decide +kernel

theorem cifarSGDWRUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part14 = some 792 := by
  decide +kernel

theorem cifarSGDWRUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part15 = some 920 := by
  decide +kernel

theorem cifarSGDWRUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part16 = some 1048 := by
  decide +kernel

theorem cifarSGDWRUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part17 = some 1176 := by
  decide +kernel

theorem cifarSGDWRUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) cifarSGDWRUpper_part18 = some 1304 := by
  decide +kernel

theorem cifarSGDWRUpper_target0 :
    queryNat cifarSGDWRUpper 1000000000000 = some 208 := by
  simp only [queryNat, cifarSGDWRUpper, queryWith,
    cifarSGDWRUpper_part0_target0,
    cifarSGDWRUpper_part1_target0,
    cifarSGDWRUpper_part2_target0,
    cifarSGDWRUpper_part3_target0,
    cifarSGDWRUpper_part4_target0,
    cifarSGDWRUpper_part5_target0,
    cifarSGDWRUpper_part6_target0,
    cifarSGDWRUpper_part7_target0,
    cifarSGDWRUpper_part8_target0,
    cifarSGDWRUpper_part9_target0,
    cifarSGDWRUpper_part10_target0,
    cifarSGDWRUpper_part11_target0,
    cifarSGDWRUpper_part12_target0,
    cifarSGDWRUpper_part13_target0,
    cifarSGDWRUpper_part14_target0,
    cifarSGDWRUpper_part15_target0,
    cifarSGDWRUpper_part16_target0,
    cifarSGDWRUpper_part17_target0,
    cifarSGDWRUpper_part18_target0]
  decide +kernel

theorem cifarSGDWRUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part0 = some 256 := by
  decide +kernel

theorem cifarSGDWRUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part1 = some 374 := by
  decide +kernel

theorem cifarSGDWRUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part2 = some 590 := by
  decide +kernel

theorem cifarSGDWRUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part3 = some 592 := by
  decide +kernel

theorem cifarSGDWRUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part4 = some 720 := by
  decide +kernel

theorem cifarSGDWRUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part5 = some 926 := by
  decide +kernel

theorem cifarSGDWRUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part6 = some 976 := by
  decide +kernel

theorem cifarSGDWRUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part7 = some 1104 := by
  decide +kernel

theorem cifarSGDWRUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part8 = some 1232 := by
  decide +kernel

theorem cifarSGDWRUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part9 = some 268 := by
  decide +kernel

theorem cifarSGDWRUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part10 = some 384 := by
  decide +kernel

theorem cifarSGDWRUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part11 = some 408 := by
  decide +kernel

theorem cifarSGDWRUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part12 = some 600 := by
  decide +kernel

theorem cifarSGDWRUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part13 = some 664 := by
  decide +kernel

theorem cifarSGDWRUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part15 = some 964 := by
  decide +kernel

theorem cifarSGDWRUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part16 = some 1048 := by
  decide +kernel

theorem cifarSGDWRUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part17 = some 1176 := by
  decide +kernel

theorem cifarSGDWRUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000000)) cifarSGDWRUpper_part18 = some 1304 := by
  decide +kernel

theorem cifarSGDWRUpper_target1 :
    queryNat cifarSGDWRUpper 100000000000 = some 256 := by
  simp only [queryNat, cifarSGDWRUpper, queryWith,
    cifarSGDWRUpper_part0_target1,
    cifarSGDWRUpper_part1_target1,
    cifarSGDWRUpper_part2_target1,
    cifarSGDWRUpper_part3_target1,
    cifarSGDWRUpper_part4_target1,
    cifarSGDWRUpper_part5_target1,
    cifarSGDWRUpper_part6_target1,
    cifarSGDWRUpper_part7_target1,
    cifarSGDWRUpper_part8_target1,
    cifarSGDWRUpper_part9_target1,
    cifarSGDWRUpper_part10_target1,
    cifarSGDWRUpper_part11_target1,
    cifarSGDWRUpper_part12_target1,
    cifarSGDWRUpper_part13_target1,
    cifarSGDWRUpper_part14_target1,
    cifarSGDWRUpper_part15_target1,
    cifarSGDWRUpper_part16_target1,
    cifarSGDWRUpper_part17_target1,
    cifarSGDWRUpper_part18_target1]
  decide +kernel

theorem cifarSGDWRUpper_part0_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part0 = some 276 := by
  decide +kernel

theorem cifarSGDWRUpper_part1_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part1 = some 416 := by
  decide +kernel

theorem cifarSGDWRUpper_part2_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part3_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part3 = some 700 := by
  decide +kernel

theorem cifarSGDWRUpper_part4_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part4 = some 720 := by
  decide +kernel

theorem cifarSGDWRUpper_part5_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part6_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part7_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part7 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part8_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part8 = some 1268 := by
  decide +kernel

theorem cifarSGDWRUpper_part9_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part9 = some 1360 := by
  decide +kernel

theorem cifarSGDWRUpper_part10_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part10 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part11_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part11 = some 426 := by
  decide +kernel

theorem cifarSGDWRUpper_part12_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part13_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part13 = some 712 := by
  decide +kernel

theorem cifarSGDWRUpper_part14_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part15_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part16_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part17_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part17 = some 1278 := by
  decide +kernel

theorem cifarSGDWRUpper_part18_target2 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000)) cifarSGDWRUpper_part18 = some 1304 := by
  decide +kernel

theorem cifarSGDWRUpper_target2 :
    queryNat cifarSGDWRUpper 10000000000 = some 276 := by
  simp only [queryNat, cifarSGDWRUpper, queryWith,
    cifarSGDWRUpper_part0_target2,
    cifarSGDWRUpper_part1_target2,
    cifarSGDWRUpper_part2_target2,
    cifarSGDWRUpper_part3_target2,
    cifarSGDWRUpper_part4_target2,
    cifarSGDWRUpper_part5_target2,
    cifarSGDWRUpper_part6_target2,
    cifarSGDWRUpper_part7_target2,
    cifarSGDWRUpper_part8_target2,
    cifarSGDWRUpper_part9_target2,
    cifarSGDWRUpper_part10_target2,
    cifarSGDWRUpper_part11_target2,
    cifarSGDWRUpper_part12_target2,
    cifarSGDWRUpper_part13_target2,
    cifarSGDWRUpper_part14_target2,
    cifarSGDWRUpper_part15_target2,
    cifarSGDWRUpper_part16_target2,
    cifarSGDWRUpper_part17_target2,
    cifarSGDWRUpper_part18_target2]
  decide +kernel

theorem cifarSGDWRUpper_part0_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part0 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part1_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part1 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part2_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part3_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part3 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part4_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part4 = some 762 := by
  decide +kernel

theorem cifarSGDWRUpper_part5_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part6_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part7_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part7 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part8_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part8 = some 1340 := by
  decide +kernel

theorem cifarSGDWRUpper_part9_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part9 = some 1360 := by
  decide +kernel

theorem cifarSGDWRUpper_part10_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part10 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part11_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part11 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part12_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part13_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part13 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part14_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part15_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part16_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part17_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part17 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part18_target3 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000)) cifarSGDWRUpper_part18 = some 1350 := by
  decide +kernel

theorem cifarSGDWRUpper_target3 :
    queryNat cifarSGDWRUpper 1000000000 = some 762 := by
  simp only [queryNat, cifarSGDWRUpper, queryWith,
    cifarSGDWRUpper_part0_target3,
    cifarSGDWRUpper_part1_target3,
    cifarSGDWRUpper_part2_target3,
    cifarSGDWRUpper_part3_target3,
    cifarSGDWRUpper_part4_target3,
    cifarSGDWRUpper_part5_target3,
    cifarSGDWRUpper_part6_target3,
    cifarSGDWRUpper_part7_target3,
    cifarSGDWRUpper_part8_target3,
    cifarSGDWRUpper_part9_target3,
    cifarSGDWRUpper_part10_target3,
    cifarSGDWRUpper_part11_target3,
    cifarSGDWRUpper_part12_target3,
    cifarSGDWRUpper_part13_target3,
    cifarSGDWRUpper_part14_target3,
    cifarSGDWRUpper_part15_target3,
    cifarSGDWRUpper_part16_target3,
    cifarSGDWRUpper_part17_target3,
    cifarSGDWRUpper_part18_target3]
  decide +kernel

theorem cifarSGDWRUpper_part0_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part0 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part1_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part1 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part2_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part2 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part3_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part3 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part4_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part4 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part5_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part5 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part6_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part6 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part7_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part7 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part8_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part8 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part9_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part9 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part10_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part10 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part11_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part11 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part12_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part12 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part13_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part13 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part14_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part14 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part15_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part15 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part16_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part16 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part17_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part17 = none := by
  decide +kernel

theorem cifarSGDWRUpper_part18_target4 :
    queryRows (fun r => decide (r.lossUnits ≤ 100000000)) cifarSGDWRUpper_part18 = none := by
  decide +kernel

theorem cifarSGDWRUpper_target4 :
    queryNat cifarSGDWRUpper 100000000 = none := by
  simp only [queryNat, cifarSGDWRUpper, queryWith,
    cifarSGDWRUpper_part0_target4,
    cifarSGDWRUpper_part1_target4,
    cifarSGDWRUpper_part2_target4,
    cifarSGDWRUpper_part3_target4,
    cifarSGDWRUpper_part4_target4,
    cifarSGDWRUpper_part5_target4,
    cifarSGDWRUpper_part6_target4,
    cifarSGDWRUpper_part7_target4,
    cifarSGDWRUpper_part8_target4,
    cifarSGDWRUpper_part9_target4,
    cifarSGDWRUpper_part10_target4,
    cifarSGDWRUpper_part11_target4,
    cifarSGDWRUpper_part12_target4,
    cifarSGDWRUpper_part13_target4,
    cifarSGDWRUpper_part14_target4,
    cifarSGDWRUpper_part15_target4,
    cifarSGDWRUpper_part16_target4,
    cifarSGDWRUpper_part17_target4,
    cifarSGDWRUpper_part18_target4]
  decide +kernel

theorem imagenetAdamLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part0 = some 204 := by
  decide +kernel

theorem imagenetAdamLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part1 = some 331 := by
  decide +kernel

theorem imagenetAdamLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part2 = some 459 := by
  decide +kernel

theorem imagenetAdamLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part3 = some 587 := by
  decide +kernel

theorem imagenetAdamLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part4 = some 715 := by
  decide +kernel

theorem imagenetAdamLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part5 = some 843 := by
  decide +kernel

theorem imagenetAdamLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part6 = some 971 := by
  decide +kernel

theorem imagenetAdamLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part7 = some 1099 := by
  decide +kernel

theorem imagenetAdamLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part8 = some 1227 := by
  decide +kernel

theorem imagenetAdamLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part9 = some 1355 := by
  decide +kernel

theorem imagenetAdamLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetAdamLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamLower_target0 :
    queryNat imagenetAdamLower 10000000000000 = some 204 := by
  simp only [queryNat, imagenetAdamLower, queryWith,
    imagenetAdamLower_part0_target0,
    imagenetAdamLower_part1_target0,
    imagenetAdamLower_part2_target0,
    imagenetAdamLower_part3_target0,
    imagenetAdamLower_part4_target0,
    imagenetAdamLower_part5_target0,
    imagenetAdamLower_part6_target0,
    imagenetAdamLower_part7_target0,
    imagenetAdamLower_part8_target0,
    imagenetAdamLower_part9_target0,
    imagenetAdamLower_part10_target0,
    imagenetAdamLower_part11_target0]
  decide +kernel

theorem imagenetAdamLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part0 = none := by
  decide +kernel

theorem imagenetAdamLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part1 = none := by
  decide +kernel

theorem imagenetAdamLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part2 = none := by
  decide +kernel

theorem imagenetAdamLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part3 = none := by
  decide +kernel

theorem imagenetAdamLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part4 = none := by
  decide +kernel

theorem imagenetAdamLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part5 = none := by
  decide +kernel

theorem imagenetAdamLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part6 = none := by
  decide +kernel

theorem imagenetAdamLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part7 = none := by
  decide +kernel

theorem imagenetAdamLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part8 = none := by
  decide +kernel

theorem imagenetAdamLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part9 = none := by
  decide +kernel

theorem imagenetAdamLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetAdamLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamLower_target1 :
    queryNat imagenetAdamLower 1000000000000 = some 1483 := by
  simp only [queryNat, imagenetAdamLower, queryWith,
    imagenetAdamLower_part0_target1,
    imagenetAdamLower_part1_target1,
    imagenetAdamLower_part2_target1,
    imagenetAdamLower_part3_target1,
    imagenetAdamLower_part4_target1,
    imagenetAdamLower_part5_target1,
    imagenetAdamLower_part6_target1,
    imagenetAdamLower_part7_target1,
    imagenetAdamLower_part8_target1,
    imagenetAdamLower_part9_target1,
    imagenetAdamLower_part10_target1,
    imagenetAdamLower_part11_target1]
  decide +kernel

theorem imagenetAdamUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part0 = some 298 := by
  decide +kernel

theorem imagenetAdamUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part1 = some 978 := by
  decide +kernel

theorem imagenetAdamUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part2 = some 1124 := by
  decide +kernel

theorem imagenetAdamUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part3 = some 1308 := by
  decide +kernel

theorem imagenetAdamUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part4 = some 1436 := by
  decide +kernel

theorem imagenetAdamUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part5 = some 216 := by
  decide +kernel

theorem imagenetAdamUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part6 = some 272 := by
  decide +kernel

theorem imagenetAdamUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part7 = some 400 := by
  decide +kernel

theorem imagenetAdamUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part8 = some 528 := by
  decide +kernel

theorem imagenetAdamUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part9 = some 656 := by
  decide +kernel

theorem imagenetAdamUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part10 = some 784 := by
  decide +kernel

theorem imagenetAdamUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part11 = some 912 := by
  decide +kernel

theorem imagenetAdamUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part12 = some 1040 := by
  decide +kernel

theorem imagenetAdamUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part13 = some 1168 := by
  decide +kernel

theorem imagenetAdamUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part14 = some 1296 := by
  decide +kernel

theorem imagenetAdamUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part15 = some 1424 := by
  decide +kernel

theorem imagenetAdamUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamUpper_part16 = some 1552 := by
  decide +kernel

theorem imagenetAdamUpper_target0 :
    queryNat imagenetAdamUpper 10000000000000 = some 216 := by
  simp only [queryNat, imagenetAdamUpper, queryWith,
    imagenetAdamUpper_part0_target0,
    imagenetAdamUpper_part1_target0,
    imagenetAdamUpper_part2_target0,
    imagenetAdamUpper_part3_target0,
    imagenetAdamUpper_part4_target0,
    imagenetAdamUpper_part5_target0,
    imagenetAdamUpper_part6_target0,
    imagenetAdamUpper_part7_target0,
    imagenetAdamUpper_part8_target0,
    imagenetAdamUpper_part9_target0,
    imagenetAdamUpper_part10_target0,
    imagenetAdamUpper_part11_target0,
    imagenetAdamUpper_part12_target0,
    imagenetAdamUpper_part13_target0,
    imagenetAdamUpper_part14_target0,
    imagenetAdamUpper_part15_target0,
    imagenetAdamUpper_part16_target0]
  decide +kernel

theorem imagenetAdamUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part0 = none := by
  decide +kernel

theorem imagenetAdamUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part1 = none := by
  decide +kernel

theorem imagenetAdamUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part2 = none := by
  decide +kernel

theorem imagenetAdamUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part3 = none := by
  decide +kernel

theorem imagenetAdamUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part4 = some 1542 := by
  decide +kernel

theorem imagenetAdamUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part5 = some 1580 := by
  decide +kernel

theorem imagenetAdamUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part6 = none := by
  decide +kernel

theorem imagenetAdamUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part7 = none := by
  decide +kernel

theorem imagenetAdamUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part8 = none := by
  decide +kernel

theorem imagenetAdamUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part9 = none := by
  decide +kernel

theorem imagenetAdamUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part10 = none := by
  decide +kernel

theorem imagenetAdamUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part11 = none := by
  decide +kernel

theorem imagenetAdamUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part12 = none := by
  decide +kernel

theorem imagenetAdamUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part13 = none := by
  decide +kernel

theorem imagenetAdamUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part14 = none := by
  decide +kernel

theorem imagenetAdamUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part15 = none := by
  decide +kernel

theorem imagenetAdamUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamUpper_part16 = some 1574 := by
  decide +kernel

theorem imagenetAdamUpper_target1 :
    queryNat imagenetAdamUpper 1000000000000 = some 1542 := by
  simp only [queryNat, imagenetAdamUpper, queryWith,
    imagenetAdamUpper_part0_target1,
    imagenetAdamUpper_part1_target1,
    imagenetAdamUpper_part2_target1,
    imagenetAdamUpper_part3_target1,
    imagenetAdamUpper_part4_target1,
    imagenetAdamUpper_part5_target1,
    imagenetAdamUpper_part6_target1,
    imagenetAdamUpper_part7_target1,
    imagenetAdamUpper_part8_target1,
    imagenetAdamUpper_part9_target1,
    imagenetAdamUpper_part10_target1,
    imagenetAdamUpper_part11_target1,
    imagenetAdamUpper_part12_target1,
    imagenetAdamUpper_part13_target1,
    imagenetAdamUpper_part14_target1,
    imagenetAdamUpper_part15_target1,
    imagenetAdamUpper_part16_target1]
  decide +kernel

theorem imagenetAdamWLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part0 = some 204 := by
  decide +kernel

theorem imagenetAdamWLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part1 = some 331 := by
  decide +kernel

theorem imagenetAdamWLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part2 = some 459 := by
  decide +kernel

theorem imagenetAdamWLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part3 = some 587 := by
  decide +kernel

theorem imagenetAdamWLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part4 = some 715 := by
  decide +kernel

theorem imagenetAdamWLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part5 = some 843 := by
  decide +kernel

theorem imagenetAdamWLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part6 = some 971 := by
  decide +kernel

theorem imagenetAdamWLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part7 = some 1099 := by
  decide +kernel

theorem imagenetAdamWLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part8 = some 1227 := by
  decide +kernel

theorem imagenetAdamWLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part9 = some 1355 := by
  decide +kernel

theorem imagenetAdamWLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetAdamWLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamWLower_target0 :
    queryNat imagenetAdamWLower 10000000000000 = some 204 := by
  simp only [queryNat, imagenetAdamWLower, queryWith,
    imagenetAdamWLower_part0_target0,
    imagenetAdamWLower_part1_target0,
    imagenetAdamWLower_part2_target0,
    imagenetAdamWLower_part3_target0,
    imagenetAdamWLower_part4_target0,
    imagenetAdamWLower_part5_target0,
    imagenetAdamWLower_part6_target0,
    imagenetAdamWLower_part7_target0,
    imagenetAdamWLower_part8_target0,
    imagenetAdamWLower_part9_target0,
    imagenetAdamWLower_part10_target0,
    imagenetAdamWLower_part11_target0]
  decide +kernel

theorem imagenetAdamWLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part0 = none := by
  decide +kernel

theorem imagenetAdamWLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part1 = none := by
  decide +kernel

theorem imagenetAdamWLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part2 = none := by
  decide +kernel

theorem imagenetAdamWLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part3 = none := by
  decide +kernel

theorem imagenetAdamWLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part4 = none := by
  decide +kernel

theorem imagenetAdamWLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part5 = none := by
  decide +kernel

theorem imagenetAdamWLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part6 = none := by
  decide +kernel

theorem imagenetAdamWLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part7 = none := by
  decide +kernel

theorem imagenetAdamWLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part8 = none := by
  decide +kernel

theorem imagenetAdamWLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part9 = some 1405 := by
  decide +kernel

theorem imagenetAdamWLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetAdamWLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamWLower_target1 :
    queryNat imagenetAdamWLower 1000000000000 = some 1405 := by
  simp only [queryNat, imagenetAdamWLower, queryWith,
    imagenetAdamWLower_part0_target1,
    imagenetAdamWLower_part1_target1,
    imagenetAdamWLower_part2_target1,
    imagenetAdamWLower_part3_target1,
    imagenetAdamWLower_part4_target1,
    imagenetAdamWLower_part5_target1,
    imagenetAdamWLower_part6_target1,
    imagenetAdamWLower_part7_target1,
    imagenetAdamWLower_part8_target1,
    imagenetAdamWLower_part9_target1,
    imagenetAdamWLower_part10_target1,
    imagenetAdamWLower_part11_target1]
  decide +kernel

theorem imagenetAdamWUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part0 = some 222 := by
  decide +kernel

theorem imagenetAdamWUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part1 = some 380 := by
  decide +kernel

theorem imagenetAdamWUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part2 = some 542 := by
  decide +kernel

theorem imagenetAdamWUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part3 = some 670 := by
  decide +kernel

theorem imagenetAdamWUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part4 = some 818 := by
  decide +kernel

theorem imagenetAdamWUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part5 = some 956 := by
  decide +kernel

theorem imagenetAdamWUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part6 = some 1084 := by
  decide +kernel

theorem imagenetAdamWUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part7 = some 1212 := by
  decide +kernel

theorem imagenetAdamWUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part8 = some 1340 := by
  decide +kernel

theorem imagenetAdamWUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part9 = some 1468 := by
  decide +kernel

theorem imagenetAdamWUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part10 = some 216 := by
  decide +kernel

theorem imagenetAdamWUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part11 = some 280 := by
  decide +kernel

theorem imagenetAdamWUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part12 = some 408 := by
  decide +kernel

theorem imagenetAdamWUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part13 = some 536 := by
  decide +kernel

theorem imagenetAdamWUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part14 = some 664 := by
  decide +kernel

theorem imagenetAdamWUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part15 = some 792 := by
  decide +kernel

theorem imagenetAdamWUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part16 = some 920 := by
  decide +kernel

theorem imagenetAdamWUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part17 = some 1048 := by
  decide +kernel

theorem imagenetAdamWUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part18 = some 1176 := by
  decide +kernel

theorem imagenetAdamWUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part19 = some 1304 := by
  decide +kernel

theorem imagenetAdamWUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part20 = some 1432 := by
  decide +kernel

theorem imagenetAdamWUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWUpper_part21 = some 1560 := by
  decide +kernel

theorem imagenetAdamWUpper_target0 :
    queryNat imagenetAdamWUpper 10000000000000 = some 216 := by
  simp only [queryNat, imagenetAdamWUpper, queryWith,
    imagenetAdamWUpper_part0_target0,
    imagenetAdamWUpper_part1_target0,
    imagenetAdamWUpper_part2_target0,
    imagenetAdamWUpper_part3_target0,
    imagenetAdamWUpper_part4_target0,
    imagenetAdamWUpper_part5_target0,
    imagenetAdamWUpper_part6_target0,
    imagenetAdamWUpper_part7_target0,
    imagenetAdamWUpper_part8_target0,
    imagenetAdamWUpper_part9_target0,
    imagenetAdamWUpper_part10_target0,
    imagenetAdamWUpper_part11_target0,
    imagenetAdamWUpper_part12_target0,
    imagenetAdamWUpper_part13_target0,
    imagenetAdamWUpper_part14_target0,
    imagenetAdamWUpper_part15_target0,
    imagenetAdamWUpper_part16_target0,
    imagenetAdamWUpper_part17_target0,
    imagenetAdamWUpper_part18_target0,
    imagenetAdamWUpper_part19_target0,
    imagenetAdamWUpper_part20_target0,
    imagenetAdamWUpper_part21_target0]
  decide +kernel

theorem imagenetAdamWUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part0 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part1 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part2 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part3 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part4 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part5 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part6 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part7 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part8 = some 1436 := by
  decide +kernel

theorem imagenetAdamWUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part9 = some 1468 := by
  decide +kernel

theorem imagenetAdamWUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part10 = some 1596 := by
  decide +kernel

theorem imagenetAdamWUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part11 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part12 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part13 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part14 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part15 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part16 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part17 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part18 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part19 = none := by
  decide +kernel

theorem imagenetAdamWUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part20 = some 1450 := by
  decide +kernel

theorem imagenetAdamWUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWUpper_part21 = some 1560 := by
  decide +kernel

theorem imagenetAdamWUpper_target1 :
    queryNat imagenetAdamWUpper 1000000000000 = some 1436 := by
  simp only [queryNat, imagenetAdamWUpper, queryWith,
    imagenetAdamWUpper_part0_target1,
    imagenetAdamWUpper_part1_target1,
    imagenetAdamWUpper_part2_target1,
    imagenetAdamWUpper_part3_target1,
    imagenetAdamWUpper_part4_target1,
    imagenetAdamWUpper_part5_target1,
    imagenetAdamWUpper_part6_target1,
    imagenetAdamWUpper_part7_target1,
    imagenetAdamWUpper_part8_target1,
    imagenetAdamWUpper_part9_target1,
    imagenetAdamWUpper_part10_target1,
    imagenetAdamWUpper_part11_target1,
    imagenetAdamWUpper_part12_target1,
    imagenetAdamWUpper_part13_target1,
    imagenetAdamWUpper_part14_target1,
    imagenetAdamWUpper_part15_target1,
    imagenetAdamWUpper_part16_target1,
    imagenetAdamWUpper_part17_target1,
    imagenetAdamWUpper_part18_target1,
    imagenetAdamWUpper_part19_target1,
    imagenetAdamWUpper_part20_target1,
    imagenetAdamWUpper_part21_target1]
  decide +kernel

theorem imagenetAdamWRLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part0 = some 204 := by
  decide +kernel

theorem imagenetAdamWRLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part1 = some 331 := by
  decide +kernel

theorem imagenetAdamWRLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part2 = some 459 := by
  decide +kernel

theorem imagenetAdamWRLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part3 = some 587 := by
  decide +kernel

theorem imagenetAdamWRLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part4 = some 715 := by
  decide +kernel

theorem imagenetAdamWRLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part5 = some 843 := by
  decide +kernel

theorem imagenetAdamWRLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part6 = some 971 := by
  decide +kernel

theorem imagenetAdamWRLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part7 = some 1099 := by
  decide +kernel

theorem imagenetAdamWRLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part8 = some 1227 := by
  decide +kernel

theorem imagenetAdamWRLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part9 = some 1355 := by
  decide +kernel

theorem imagenetAdamWRLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetAdamWRLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamWRLower_target0 :
    queryNat imagenetAdamWRLower 10000000000000 = some 204 := by
  simp only [queryNat, imagenetAdamWRLower, queryWith,
    imagenetAdamWRLower_part0_target0,
    imagenetAdamWRLower_part1_target0,
    imagenetAdamWRLower_part2_target0,
    imagenetAdamWRLower_part3_target0,
    imagenetAdamWRLower_part4_target0,
    imagenetAdamWRLower_part5_target0,
    imagenetAdamWRLower_part6_target0,
    imagenetAdamWRLower_part7_target0,
    imagenetAdamWRLower_part8_target0,
    imagenetAdamWRLower_part9_target0,
    imagenetAdamWRLower_part10_target0,
    imagenetAdamWRLower_part11_target0]
  decide +kernel

theorem imagenetAdamWRLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part0 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part1 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part2 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part3 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part4 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part5 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part6 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part7 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part8 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part9 = none := by
  decide +kernel

theorem imagenetAdamWRLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part10 = some 1569 := by
  decide +kernel

theorem imagenetAdamWRLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetAdamWRLower_target1 :
    queryNat imagenetAdamWRLower 1000000000000 = some 1569 := by
  simp only [queryNat, imagenetAdamWRLower, queryWith,
    imagenetAdamWRLower_part0_target1,
    imagenetAdamWRLower_part1_target1,
    imagenetAdamWRLower_part2_target1,
    imagenetAdamWRLower_part3_target1,
    imagenetAdamWRLower_part4_target1,
    imagenetAdamWRLower_part5_target1,
    imagenetAdamWRLower_part6_target1,
    imagenetAdamWRLower_part7_target1,
    imagenetAdamWRLower_part8_target1,
    imagenetAdamWRLower_part9_target1,
    imagenetAdamWRLower_part10_target1,
    imagenetAdamWRLower_part11_target1]
  decide +kernel

theorem imagenetAdamWRUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part0 = some 220 := by
  decide +kernel

theorem imagenetAdamWRUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part1 = some 348 := by
  decide +kernel

theorem imagenetAdamWRUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part2 = some 476 := by
  decide +kernel

theorem imagenetAdamWRUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part3 = some 612 := by
  decide +kernel

theorem imagenetAdamWRUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part4 = some 740 := by
  decide +kernel

theorem imagenetAdamWRUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part5 = some 868 := by
  decide +kernel

theorem imagenetAdamWRUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part6 = some 1010 := by
  decide +kernel

theorem imagenetAdamWRUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part7 = some 1138 := by
  decide +kernel

theorem imagenetAdamWRUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part8 = some 1266 := by
  decide +kernel

theorem imagenetAdamWRUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part9 = some 1394 := by
  decide +kernel

theorem imagenetAdamWRUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part10 = some 1522 := by
  decide +kernel

theorem imagenetAdamWRUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part11 = some 216 := by
  decide +kernel

theorem imagenetAdamWRUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part12 = some 334 := by
  decide +kernel

theorem imagenetAdamWRUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part13 = some 462 := by
  decide +kernel

theorem imagenetAdamWRUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part14 = some 590 := by
  decide +kernel

theorem imagenetAdamWRUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part15 = some 718 := by
  decide +kernel

theorem imagenetAdamWRUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part16 = some 846 := by
  decide +kernel

theorem imagenetAdamWRUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part17 = some 974 := by
  decide +kernel

theorem imagenetAdamWRUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part18 = some 1102 := by
  decide +kernel

theorem imagenetAdamWRUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part19 = some 1230 := by
  decide +kernel

theorem imagenetAdamWRUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part20 = some 1358 := by
  decide +kernel

theorem imagenetAdamWRUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part21 = some 1486 := by
  decide +kernel

theorem imagenetAdamWRUpper_part22_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetAdamWRUpper_part22 = some 1614 := by
  decide +kernel

theorem imagenetAdamWRUpper_target0 :
    queryNat imagenetAdamWRUpper 10000000000000 = some 216 := by
  simp only [queryNat, imagenetAdamWRUpper, queryWith,
    imagenetAdamWRUpper_part0_target0,
    imagenetAdamWRUpper_part1_target0,
    imagenetAdamWRUpper_part2_target0,
    imagenetAdamWRUpper_part3_target0,
    imagenetAdamWRUpper_part4_target0,
    imagenetAdamWRUpper_part5_target0,
    imagenetAdamWRUpper_part6_target0,
    imagenetAdamWRUpper_part7_target0,
    imagenetAdamWRUpper_part8_target0,
    imagenetAdamWRUpper_part9_target0,
    imagenetAdamWRUpper_part10_target0,
    imagenetAdamWRUpper_part11_target0,
    imagenetAdamWRUpper_part12_target0,
    imagenetAdamWRUpper_part13_target0,
    imagenetAdamWRUpper_part14_target0,
    imagenetAdamWRUpper_part15_target0,
    imagenetAdamWRUpper_part16_target0,
    imagenetAdamWRUpper_part17_target0,
    imagenetAdamWRUpper_part18_target0,
    imagenetAdamWRUpper_part19_target0,
    imagenetAdamWRUpper_part20_target0,
    imagenetAdamWRUpper_part21_target0,
    imagenetAdamWRUpper_part22_target0]
  decide +kernel

theorem imagenetAdamWRUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part0 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part1 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part2 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part3 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part4 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part5 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part6 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part7 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part8 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part9 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part10 = some 1598 := by
  decide +kernel

theorem imagenetAdamWRUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part11 = some 1650 := by
  decide +kernel

theorem imagenetAdamWRUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part12 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part13 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part14 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part15 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part16 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part17 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part18 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part19 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part20 = none := by
  decide +kernel

theorem imagenetAdamWRUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part21 = some 1612 := by
  decide +kernel

theorem imagenetAdamWRUpper_part22_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetAdamWRUpper_part22 = some 1614 := by
  decide +kernel

theorem imagenetAdamWRUpper_target1 :
    queryNat imagenetAdamWRUpper 1000000000000 = some 1598 := by
  simp only [queryNat, imagenetAdamWRUpper, queryWith,
    imagenetAdamWRUpper_part0_target1,
    imagenetAdamWRUpper_part1_target1,
    imagenetAdamWRUpper_part2_target1,
    imagenetAdamWRUpper_part3_target1,
    imagenetAdamWRUpper_part4_target1,
    imagenetAdamWRUpper_part5_target1,
    imagenetAdamWRUpper_part6_target1,
    imagenetAdamWRUpper_part7_target1,
    imagenetAdamWRUpper_part8_target1,
    imagenetAdamWRUpper_part9_target1,
    imagenetAdamWRUpper_part10_target1,
    imagenetAdamWRUpper_part11_target1,
    imagenetAdamWRUpper_part12_target1,
    imagenetAdamWRUpper_part13_target1,
    imagenetAdamWRUpper_part14_target1,
    imagenetAdamWRUpper_part15_target1,
    imagenetAdamWRUpper_part16_target1,
    imagenetAdamWRUpper_part17_target1,
    imagenetAdamWRUpper_part18_target1,
    imagenetAdamWRUpper_part19_target1,
    imagenetAdamWRUpper_part20_target1,
    imagenetAdamWRUpper_part21_target1,
    imagenetAdamWRUpper_part22_target1]
  decide +kernel

theorem imagenetSGDWLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part0 = some 204 := by
  decide +kernel

theorem imagenetSGDWLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part1 = some 331 := by
  decide +kernel

theorem imagenetSGDWLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part2 = some 459 := by
  decide +kernel

theorem imagenetSGDWLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part3 = some 587 := by
  decide +kernel

theorem imagenetSGDWLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part4 = some 715 := by
  decide +kernel

theorem imagenetSGDWLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part5 = some 843 := by
  decide +kernel

theorem imagenetSGDWLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part6 = some 971 := by
  decide +kernel

theorem imagenetSGDWLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part7 = some 1099 := by
  decide +kernel

theorem imagenetSGDWLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part8 = some 1227 := by
  decide +kernel

theorem imagenetSGDWLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part9 = some 1355 := by
  decide +kernel

theorem imagenetSGDWLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetSGDWLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetSGDWLower_target0 :
    queryNat imagenetSGDWLower 10000000000000 = some 204 := by
  simp only [queryNat, imagenetSGDWLower, queryWith,
    imagenetSGDWLower_part0_target0,
    imagenetSGDWLower_part1_target0,
    imagenetSGDWLower_part2_target0,
    imagenetSGDWLower_part3_target0,
    imagenetSGDWLower_part4_target0,
    imagenetSGDWLower_part5_target0,
    imagenetSGDWLower_part6_target0,
    imagenetSGDWLower_part7_target0,
    imagenetSGDWLower_part8_target0,
    imagenetSGDWLower_part9_target0,
    imagenetSGDWLower_part10_target0,
    imagenetSGDWLower_part11_target0]
  decide +kernel

theorem imagenetSGDWLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part0 = none := by
  decide +kernel

theorem imagenetSGDWLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part1 = none := by
  decide +kernel

theorem imagenetSGDWLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part2 = none := by
  decide +kernel

theorem imagenetSGDWLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part3 = none := by
  decide +kernel

theorem imagenetSGDWLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part4 = none := by
  decide +kernel

theorem imagenetSGDWLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part5 = none := by
  decide +kernel

theorem imagenetSGDWLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part6 = none := by
  decide +kernel

theorem imagenetSGDWLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part7 = none := by
  decide +kernel

theorem imagenetSGDWLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part8 = none := by
  decide +kernel

theorem imagenetSGDWLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part9 = some 1459 := by
  decide +kernel

theorem imagenetSGDWLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetSGDWLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetSGDWLower_target1 :
    queryNat imagenetSGDWLower 1000000000000 = some 1459 := by
  simp only [queryNat, imagenetSGDWLower, queryWith,
    imagenetSGDWLower_part0_target1,
    imagenetSGDWLower_part1_target1,
    imagenetSGDWLower_part2_target1,
    imagenetSGDWLower_part3_target1,
    imagenetSGDWLower_part4_target1,
    imagenetSGDWLower_part5_target1,
    imagenetSGDWLower_part6_target1,
    imagenetSGDWLower_part7_target1,
    imagenetSGDWLower_part8_target1,
    imagenetSGDWLower_part9_target1,
    imagenetSGDWLower_part10_target1,
    imagenetSGDWLower_part11_target1]
  decide +kernel

theorem imagenetSGDWUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part0 = some 236 := by
  decide +kernel

theorem imagenetSGDWUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part1 = some 396 := by
  decide +kernel

theorem imagenetSGDWUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part2 = some 556 := by
  decide +kernel

theorem imagenetSGDWUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part3 = some 684 := by
  decide +kernel

theorem imagenetSGDWUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part4 = some 836 := by
  decide +kernel

theorem imagenetSGDWUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part5 = some 974 := by
  decide +kernel

theorem imagenetSGDWUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part6 = some 1102 := by
  decide +kernel

theorem imagenetSGDWUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part7 = some 1230 := by
  decide +kernel

theorem imagenetSGDWUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part8 = some 1358 := by
  decide +kernel

theorem imagenetSGDWUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part9 = some 1486 := by
  decide +kernel

theorem imagenetSGDWUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part10 = some 216 := by
  decide +kernel

theorem imagenetSGDWUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part11 = some 298 := by
  decide +kernel

theorem imagenetSGDWUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part12 = some 426 := by
  decide +kernel

theorem imagenetSGDWUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part13 = some 554 := by
  decide +kernel

theorem imagenetSGDWUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part14 = some 682 := by
  decide +kernel

theorem imagenetSGDWUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part15 = some 810 := by
  decide +kernel

theorem imagenetSGDWUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part16 = some 938 := by
  decide +kernel

theorem imagenetSGDWUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part17 = some 1066 := by
  decide +kernel

theorem imagenetSGDWUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part18 = some 1194 := by
  decide +kernel

theorem imagenetSGDWUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part19 = some 1322 := by
  decide +kernel

theorem imagenetSGDWUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part20 = some 1450 := by
  decide +kernel

theorem imagenetSGDWUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWUpper_part21 = some 1578 := by
  decide +kernel

theorem imagenetSGDWUpper_target0 :
    queryNat imagenetSGDWUpper 10000000000000 = some 216 := by
  simp only [queryNat, imagenetSGDWUpper, queryWith,
    imagenetSGDWUpper_part0_target0,
    imagenetSGDWUpper_part1_target0,
    imagenetSGDWUpper_part2_target0,
    imagenetSGDWUpper_part3_target0,
    imagenetSGDWUpper_part4_target0,
    imagenetSGDWUpper_part5_target0,
    imagenetSGDWUpper_part6_target0,
    imagenetSGDWUpper_part7_target0,
    imagenetSGDWUpper_part8_target0,
    imagenetSGDWUpper_part9_target0,
    imagenetSGDWUpper_part10_target0,
    imagenetSGDWUpper_part11_target0,
    imagenetSGDWUpper_part12_target0,
    imagenetSGDWUpper_part13_target0,
    imagenetSGDWUpper_part14_target0,
    imagenetSGDWUpper_part15_target0,
    imagenetSGDWUpper_part16_target0,
    imagenetSGDWUpper_part17_target0,
    imagenetSGDWUpper_part18_target0,
    imagenetSGDWUpper_part19_target0,
    imagenetSGDWUpper_part20_target0,
    imagenetSGDWUpper_part21_target0]
  decide +kernel

theorem imagenetSGDWUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part0 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part1 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part2 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part3 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part4 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part5 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part6 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part7 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part8 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part9 = some 1490 := by
  decide +kernel

theorem imagenetSGDWUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part10 = some 1614 := by
  decide +kernel

theorem imagenetSGDWUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part11 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part12 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part13 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part14 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part15 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part16 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part17 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part18 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part19 = none := by
  decide +kernel

theorem imagenetSGDWUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part20 = some 1504 := by
  decide +kernel

theorem imagenetSGDWUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWUpper_part21 = some 1578 := by
  decide +kernel

theorem imagenetSGDWUpper_target1 :
    queryNat imagenetSGDWUpper 1000000000000 = some 1490 := by
  simp only [queryNat, imagenetSGDWUpper, queryWith,
    imagenetSGDWUpper_part0_target1,
    imagenetSGDWUpper_part1_target1,
    imagenetSGDWUpper_part2_target1,
    imagenetSGDWUpper_part3_target1,
    imagenetSGDWUpper_part4_target1,
    imagenetSGDWUpper_part5_target1,
    imagenetSGDWUpper_part6_target1,
    imagenetSGDWUpper_part7_target1,
    imagenetSGDWUpper_part8_target1,
    imagenetSGDWUpper_part9_target1,
    imagenetSGDWUpper_part10_target1,
    imagenetSGDWUpper_part11_target1,
    imagenetSGDWUpper_part12_target1,
    imagenetSGDWUpper_part13_target1,
    imagenetSGDWUpper_part14_target1,
    imagenetSGDWUpper_part15_target1,
    imagenetSGDWUpper_part16_target1,
    imagenetSGDWUpper_part17_target1,
    imagenetSGDWUpper_part18_target1,
    imagenetSGDWUpper_part19_target1,
    imagenetSGDWUpper_part20_target1,
    imagenetSGDWUpper_part21_target1]
  decide +kernel

theorem imagenetSGDWRLower_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part0 = some 204 := by
  decide +kernel

theorem imagenetSGDWRLower_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part1 = some 331 := by
  decide +kernel

theorem imagenetSGDWRLower_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part2 = some 459 := by
  decide +kernel

theorem imagenetSGDWRLower_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part3 = some 587 := by
  decide +kernel

theorem imagenetSGDWRLower_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part4 = some 715 := by
  decide +kernel

theorem imagenetSGDWRLower_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part5 = some 843 := by
  decide +kernel

theorem imagenetSGDWRLower_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part6 = some 971 := by
  decide +kernel

theorem imagenetSGDWRLower_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part7 = some 1099 := by
  decide +kernel

theorem imagenetSGDWRLower_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part8 = some 1227 := by
  decide +kernel

theorem imagenetSGDWRLower_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part9 = some 1355 := by
  decide +kernel

theorem imagenetSGDWRLower_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part10 = some 1483 := by
  decide +kernel

theorem imagenetSGDWRLower_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetSGDWRLower_target0 :
    queryNat imagenetSGDWRLower 10000000000000 = some 204 := by
  simp only [queryNat, imagenetSGDWRLower, queryWith,
    imagenetSGDWRLower_part0_target0,
    imagenetSGDWRLower_part1_target0,
    imagenetSGDWRLower_part2_target0,
    imagenetSGDWRLower_part3_target0,
    imagenetSGDWRLower_part4_target0,
    imagenetSGDWRLower_part5_target0,
    imagenetSGDWRLower_part6_target0,
    imagenetSGDWRLower_part7_target0,
    imagenetSGDWRLower_part8_target0,
    imagenetSGDWRLower_part9_target0,
    imagenetSGDWRLower_part10_target0,
    imagenetSGDWRLower_part11_target0]
  decide +kernel

theorem imagenetSGDWRLower_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part0 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part1 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part2 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part3 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part4 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part5 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part6 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part7 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part8 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part9 = none := by
  decide +kernel

theorem imagenetSGDWRLower_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part10 = some 1601 := by
  decide +kernel

theorem imagenetSGDWRLower_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRLower_part11 = some 1611 := by
  decide +kernel

theorem imagenetSGDWRLower_target1 :
    queryNat imagenetSGDWRLower 1000000000000 = some 1601 := by
  simp only [queryNat, imagenetSGDWRLower, queryWith,
    imagenetSGDWRLower_part0_target1,
    imagenetSGDWRLower_part1_target1,
    imagenetSGDWRLower_part2_target1,
    imagenetSGDWRLower_part3_target1,
    imagenetSGDWRLower_part4_target1,
    imagenetSGDWRLower_part5_target1,
    imagenetSGDWRLower_part6_target1,
    imagenetSGDWRLower_part7_target1,
    imagenetSGDWRLower_part8_target1,
    imagenetSGDWRLower_part9_target1,
    imagenetSGDWRLower_part10_target1,
    imagenetSGDWRLower_part11_target1]
  decide +kernel

theorem imagenetSGDWRUpper_part0_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part0 = some 212 := by
  decide +kernel

theorem imagenetSGDWRUpper_part1_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part1 = some 340 := by
  decide +kernel

theorem imagenetSGDWRUpper_part2_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part2 = some 468 := by
  decide +kernel

theorem imagenetSGDWRUpper_part3_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part3 = some 596 := by
  decide +kernel

theorem imagenetSGDWRUpper_part4_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part4 = some 724 := by
  decide +kernel

theorem imagenetSGDWRUpper_part5_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part5 = some 852 := by
  decide +kernel

theorem imagenetSGDWRUpper_part6_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part6 = some 980 := by
  decide +kernel

theorem imagenetSGDWRUpper_part7_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part7 = some 1108 := by
  decide +kernel

theorem imagenetSGDWRUpper_part8_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part8 = some 1236 := by
  decide +kernel

theorem imagenetSGDWRUpper_part9_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part9 = some 1364 := by
  decide +kernel

theorem imagenetSGDWRUpper_part10_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part10 = some 1492 := by
  decide +kernel

theorem imagenetSGDWRUpper_part11_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part11 = some 216 := by
  decide +kernel

theorem imagenetSGDWRUpper_part12_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part12 = some 304 := by
  decide +kernel

theorem imagenetSGDWRUpper_part13_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part13 = some 432 := by
  decide +kernel

theorem imagenetSGDWRUpper_part14_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part14 = some 560 := by
  decide +kernel

theorem imagenetSGDWRUpper_part15_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part15 = some 688 := by
  decide +kernel

theorem imagenetSGDWRUpper_part16_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part16 = some 816 := by
  decide +kernel

theorem imagenetSGDWRUpper_part17_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part17 = some 944 := by
  decide +kernel

theorem imagenetSGDWRUpper_part18_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part18 = some 1072 := by
  decide +kernel

theorem imagenetSGDWRUpper_part19_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part19 = some 1200 := by
  decide +kernel

theorem imagenetSGDWRUpper_part20_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part20 = some 1328 := by
  decide +kernel

theorem imagenetSGDWRUpper_part21_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part21 = some 1456 := by
  decide +kernel

theorem imagenetSGDWRUpper_part22_target0 :
    queryRows (fun r => decide (r.lossUnits ≤ 10000000000000)) imagenetSGDWRUpper_part22 = some 1584 := by
  decide +kernel

theorem imagenetSGDWRUpper_target0 :
    queryNat imagenetSGDWRUpper 10000000000000 = some 212 := by
  simp only [queryNat, imagenetSGDWRUpper, queryWith,
    imagenetSGDWRUpper_part0_target0,
    imagenetSGDWRUpper_part1_target0,
    imagenetSGDWRUpper_part2_target0,
    imagenetSGDWRUpper_part3_target0,
    imagenetSGDWRUpper_part4_target0,
    imagenetSGDWRUpper_part5_target0,
    imagenetSGDWRUpper_part6_target0,
    imagenetSGDWRUpper_part7_target0,
    imagenetSGDWRUpper_part8_target0,
    imagenetSGDWRUpper_part9_target0,
    imagenetSGDWRUpper_part10_target0,
    imagenetSGDWRUpper_part11_target0,
    imagenetSGDWRUpper_part12_target0,
    imagenetSGDWRUpper_part13_target0,
    imagenetSGDWRUpper_part14_target0,
    imagenetSGDWRUpper_part15_target0,
    imagenetSGDWRUpper_part16_target0,
    imagenetSGDWRUpper_part17_target0,
    imagenetSGDWRUpper_part18_target0,
    imagenetSGDWRUpper_part19_target0,
    imagenetSGDWRUpper_part20_target0,
    imagenetSGDWRUpper_part21_target0,
    imagenetSGDWRUpper_part22_target0]
  decide +kernel

theorem imagenetSGDWRUpper_part0_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part0 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part1_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part1 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part2_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part2 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part3_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part3 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part4_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part4 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part5_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part5 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part6_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part6 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part7_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part7 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part8_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part8 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part9_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part9 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part10_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part10 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part11_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part11 = some 1640 := by
  decide +kernel

theorem imagenetSGDWRUpper_part12_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part12 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part13_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part13 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part14_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part14 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part15_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part15 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part16_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part16 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part17_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part17 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part18_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part18 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part19_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part19 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part20_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part20 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part21_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part21 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_part22_target1 :
    queryRows (fun r => decide (r.lossUnits ≤ 1000000000000)) imagenetSGDWRUpper_part22 = none := by
  decide +kernel

theorem imagenetSGDWRUpper_target1 :
    queryNat imagenetSGDWRUpper 1000000000000 = some 1640 := by
  simp only [queryNat, imagenetSGDWRUpper, queryWith,
    imagenetSGDWRUpper_part0_target1,
    imagenetSGDWRUpper_part1_target1,
    imagenetSGDWRUpper_part2_target1,
    imagenetSGDWRUpper_part3_target1,
    imagenetSGDWRUpper_part4_target1,
    imagenetSGDWRUpper_part5_target1,
    imagenetSGDWRUpper_part6_target1,
    imagenetSGDWRUpper_part7_target1,
    imagenetSGDWRUpper_part8_target1,
    imagenetSGDWRUpper_part9_target1,
    imagenetSGDWRUpper_part10_target1,
    imagenetSGDWRUpper_part11_target1,
    imagenetSGDWRUpper_part12_target1,
    imagenetSGDWRUpper_part13_target1,
    imagenetSGDWRUpper_part14_target1,
    imagenetSGDWRUpper_part15_target1,
    imagenetSGDWRUpper_part16_target1,
    imagenetSGDWRUpper_part17_target1,
    imagenetSGDWRUpper_part18_target1,
    imagenetSGDWRUpper_part19_target1,
    imagenetSGDWRUpper_part20_target1,
    imagenetSGDWRUpper_part21_target1,
    imagenetSGDWRUpper_part22_target1]
  decide +kernel

theorem cifar_AdamWR_minus_SGDWR_target0 :
    comparison .cifar .adamwr .sgdwr 1000000000000 =
      (.guaranteed, .guaranteed, some ((-252 / 29), (324 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWRLower_target0, cifarAdamWRUpper_target0, cifarSGDWRLower_target0, cifarSGDWRUpper_target0, status, difference]

theorem cifar_AdamWR_minus_SGDWR_target1 :
    comparison .cifar .adamwr .sgdwr 100000000000 =
      (.guaranteed, .guaranteed, some ((-900 / 29), (108 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWRLower_target1, cifarAdamWRUpper_target1, cifarSGDWRLower_target1, cifarSGDWRUpper_target1, status, difference]

theorem cifar_AdamWR_minus_SGDWR_target2 :
    comparison .cifar .adamwr .sgdwr 10000000000 =
      (.guaranteed, .guaranteed, some ((-612 / 29), (396 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWRLower_target2, cifarAdamWRUpper_target2, cifarSGDWRLower_target2, cifarSGDWRUpper_target2, status, difference]

theorem cifar_AdamWR_minus_SGDWR_target3 :
    comparison .cifar .adamwr .sgdwr 1000000000 =
      (.guaranteed, .guaranteed, some ((-1188 / 29), (468 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWRLower_target3, cifarAdamWRUpper_target3, cifarSGDWRLower_target3, cifarSGDWRUpper_target3, status, difference]

theorem cifar_AdamWR_minus_SGDWR_target4 :
    comparison .cifar .adamwr .sgdwr 100000000 =
      (.nonAttainment, .nonAttainment, none) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWRLower_target4, cifarAdamWRUpper_target4, cifarSGDWRLower_target4, cifarSGDWRUpper_target4, status, difference]

theorem cifar_AdamWR_minus_SGDWR_all_printed :
    (majorTargets .cifar).map
      (comparison .cifar .adamwr .sgdwr) =
    [(.guaranteed, .guaranteed, some ((-252 / 29), (324 / 29))),
     (.guaranteed, .guaranteed, some ((-900 / 29), (108 / 29))),
     (.guaranteed, .guaranteed, some ((-612 / 29), (396 / 29))),
     (.guaranteed, .guaranteed, some ((-1188 / 29), (468 / 29))),
     (.nonAttainment, .nonAttainment, none)] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    cifar_AdamWR_minus_SGDWR_target0,
    cifar_AdamWR_minus_SGDWR_target1,
    cifar_AdamWR_minus_SGDWR_target2,
    cifar_AdamWR_minus_SGDWR_target3,
    cifar_AdamWR_minus_SGDWR_target4]

theorem cifar_AdamW_minus_SGDW_target0 :
    comparison .cifar .adamw .sgdw 1000000000000 =
      (.guaranteed, .guaranteed, some ((-540 / 29), (324 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWLower_target0, cifarAdamWUpper_target0, cifarSGDWLower_target0, cifarSGDWUpper_target0, status, difference]

theorem cifar_AdamW_minus_SGDW_target1 :
    comparison .cifar .adamw .sgdw 100000000000 =
      (.guaranteed, .guaranteed, some ((-3060 / 29), (1404 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWLower_target1, cifarAdamWUpper_target1, cifarSGDWLower_target1, cifarSGDWUpper_target1, status, difference]

theorem cifar_AdamW_minus_SGDW_target2 :
    comparison .cifar .adamw .sgdw 10000000000 =
      (.guaranteed, .guaranteed, some ((-37116 / 29), (33804 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWLower_target2, cifarAdamWUpper_target2, cifarSGDWLower_target2, cifarSGDWUpper_target2, status, difference]

theorem cifar_AdamW_minus_SGDW_target3 :
    comparison .cifar .adamw .sgdw 1000000000 =
      (.guaranteed, .guaranteed, some ((-24948 / 29), (25668 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWLower_target3, cifarAdamWUpper_target3, cifarSGDWLower_target3, cifarSGDWUpper_target3, status, difference]

theorem cifar_AdamW_minus_SGDW_target4 :
    comparison .cifar .adamw .sgdw 100000000 =
      (.guaranteed, .nonAttainment, none) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamWLower_target4, cifarAdamWUpper_target4, cifarSGDWLower_target4, cifarSGDWUpper_target4, status, difference]

theorem cifar_AdamW_minus_SGDW_all_printed :
    (majorTargets .cifar).map
      (comparison .cifar .adamw .sgdw) =
    [(.guaranteed, .guaranteed, some ((-540 / 29), (324 / 29))),
     (.guaranteed, .guaranteed, some ((-3060 / 29), (1404 / 29))),
     (.guaranteed, .guaranteed, some ((-37116 / 29), (33804 / 29))),
     (.guaranteed, .guaranteed, some ((-24948 / 29), (25668 / 29))),
     (.guaranteed, .nonAttainment, none)] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    cifar_AdamW_minus_SGDW_target0,
    cifar_AdamW_minus_SGDW_target1,
    cifar_AdamW_minus_SGDW_target2,
    cifar_AdamW_minus_SGDW_target3,
    cifar_AdamW_minus_SGDW_target4]

theorem cifar_Adam_minus_SGDW_target0 :
    comparison .cifar .adam .sgdw 1000000000000 =
      (.guaranteed, .guaranteed, some ((-540 / 29), (540 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamLower_target0, cifarAdamUpper_target0, cifarSGDWLower_target0, cifarSGDWUpper_target0, status, difference]

theorem cifar_Adam_minus_SGDW_target1 :
    comparison .cifar .adam .sgdw 100000000000 =
      (.guaranteed, .guaranteed, some ((-3060 / 29), (1332 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamLower_target1, cifarAdamUpper_target1, cifarSGDWLower_target1, cifarSGDWUpper_target1, status, difference]

theorem cifar_Adam_minus_SGDW_target2 :
    comparison .cifar .adam .sgdw 10000000000 =
      (.guaranteed, .guaranteed, some ((-36900 / 29), (34308 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamLower_target2, cifarAdamUpper_target2, cifarSGDWLower_target2, cifarSGDWUpper_target2, status, difference]

theorem cifar_Adam_minus_SGDW_target3 :
    comparison .cifar .adam .sgdw 1000000000 =
      (.guaranteed, .guaranteed, some ((-24948 / 29), (27756 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamLower_target3, cifarAdamUpper_target3, cifarSGDWLower_target3, cifarSGDWUpper_target3, status, difference]

theorem cifar_Adam_minus_SGDW_target4 :
    comparison .cifar .adam .sgdw 100000000 =
      (.nonAttainment, .nonAttainment, none) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    cifarAdamLower_target4, cifarAdamUpper_target4, cifarSGDWLower_target4, cifarSGDWUpper_target4, status, difference]

theorem cifar_Adam_minus_SGDW_all_printed :
    (majorTargets .cifar).map
      (comparison .cifar .adam .sgdw) =
    [(.guaranteed, .guaranteed, some ((-540 / 29), (540 / 29))),
     (.guaranteed, .guaranteed, some ((-3060 / 29), (1332 / 29))),
     (.guaranteed, .guaranteed, some ((-36900 / 29), (34308 / 29))),
     (.guaranteed, .guaranteed, some ((-24948 / 29), (27756 / 29))),
     (.nonAttainment, .nonAttainment, none)] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    cifar_Adam_minus_SGDW_target0,
    cifar_Adam_minus_SGDW_target1,
    cifar_Adam_minus_SGDW_target2,
    cifar_Adam_minus_SGDW_target3,
    cifar_Adam_minus_SGDW_target4]

theorem imagenet_AdamWR_minus_SGDWR_target0 :
    comparison .imagenet .adamwr .sgdwr 10000000000000 =
      (.guaranteed, .guaranteed, some ((-24 / 29), (36 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamWRLower_target0, imagenetAdamWRUpper_target0, imagenetSGDWRLower_target0, imagenetSGDWRUpper_target0, status, difference]

theorem imagenet_AdamWR_minus_SGDWR_target1 :
    comparison .imagenet .adamwr .sgdwr 1000000000000 =
      (.guaranteed, .guaranteed, some ((-213 / 29), (-25 / 81))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamWRLower_target1, imagenetAdamWRUpper_target1, imagenetSGDWRLower_target1, imagenetSGDWRUpper_target1, status, difference]

theorem imagenet_AdamWR_minus_SGDWR_all_printed :
    (majorTargets .imagenet).map
      (comparison .imagenet .adamwr .sgdwr) =
    [(.guaranteed, .guaranteed, some ((-24 / 29), (36 / 29))),
     (.guaranteed, .guaranteed, some ((-213 / 29), (-25 / 81)))] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    imagenet_AdamWR_minus_SGDWR_target0,
    imagenet_AdamWR_minus_SGDWR_target1]

theorem imagenet_AdamW_minus_SGDW_target0 :
    comparison .imagenet .adamw .sgdw 10000000000000 =
      (.guaranteed, .guaranteed, some ((-36 / 29), (36 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamWLower_target0, imagenetAdamWUpper_target0, imagenetSGDWLower_target0, imagenetSGDWUpper_target0, status, difference]

theorem imagenet_AdamW_minus_SGDW_target1 :
    comparison .imagenet .adamw .sgdw 1000000000000 =
      (.guaranteed, .guaranteed, some ((-255 / 29), (-575 / 243))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamWLower_target1, imagenetAdamWUpper_target1, imagenetSGDWLower_target1, imagenetSGDWUpper_target1, status, difference]

theorem imagenet_AdamW_minus_SGDW_all_printed :
    (majorTargets .imagenet).map
      (comparison .imagenet .adamw .sgdw) =
    [(.guaranteed, .guaranteed, some ((-36 / 29), (36 / 29))),
     (.guaranteed, .guaranteed, some ((-255 / 29), (-575 / 243)))] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    imagenet_AdamW_minus_SGDW_target0,
    imagenet_AdamW_minus_SGDW_target1]

theorem imagenet_Adam_minus_SGDW_target0 :
    comparison .imagenet .adam .sgdw 10000000000000 =
      (.guaranteed, .guaranteed, some ((-36 / 29), (36 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamLower_target0, imagenetAdamUpper_target0, imagenetSGDWLower_target0, imagenetSGDWUpper_target0, status, difference]

theorem imagenet_Adam_minus_SGDW_target1 :
    comparison .imagenet .adam .sgdw 1000000000000 =
      (.guaranteed, .guaranteed, some ((-21 / 29), (249 / 29))) := by
  norm_num [comparison, actualQueryNat, lower, upper, epochMaximum,
    imagenetAdamLower_target1, imagenetAdamUpper_target1, imagenetSGDWLower_target1, imagenetSGDWUpper_target1, status, difference]

theorem imagenet_Adam_minus_SGDW_all_printed :
    (majorTargets .imagenet).map
      (comparison .imagenet .adam .sgdw) =
    [(.guaranteed, .guaranteed, some ((-36 / 29), (36 / 29))),
     (.guaranteed, .guaranteed, some ((-21 / 29), (249 / 29)))] := by
  simp only [majorTargets, List.map_cons, List.map_nil,
    imagenet_Adam_minus_SGDW_target0,
    imagenet_Adam_minus_SGDW_target1]

end AdamW.ReportedTrainingDisplay.Checks

