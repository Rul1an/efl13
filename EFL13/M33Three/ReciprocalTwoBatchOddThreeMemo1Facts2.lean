module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_0_5 : Memo.valid (kit.bits 2) 0 ((data2.drop 0).take 5) = true := by decide +kernel

theorem fact2_5_10 : Memo.valid (kit.bits 2) 5 ((data2.drop 5).take 5) = true := by decide +kernel

theorem fact2_10_15 : Memo.valid (kit.bits 2) 10 ((data2.drop 10).take 5) = true := by decide +kernel

theorem fact2_15_20 : Memo.valid (kit.bits 2) 15 ((data2.drop 15).take 5) = true := by decide +kernel

theorem fact2_20_25 : Memo.valid (kit.bits 2) 20 ((data2.drop 20).take 5) = true := by decide +kernel

theorem fact2_25_30 : Memo.valid (kit.bits 2) 25 ((data2.drop 25).take 5) = true := by decide +kernel

theorem fact2_30_35 : Memo.valid (kit.bits 2) 30 ((data2.drop 30).take 5) = true := by decide +kernel

theorem fact2_35_40 : Memo.valid (kit.bits 2) 35 ((data2.drop 35).take 5) = true := by decide +kernel

theorem fact2_40_45 : Memo.valid (kit.bits 2) 40 ((data2.drop 40).take 5) = true := by decide +kernel

theorem fact2_45_50 : Memo.valid (kit.bits 2) 45 ((data2.drop 45).take 5) = true := by decide +kernel

theorem fact2_50_55 : Memo.valid (kit.bits 2) 50 ((data2.drop 50).take 5) = true := by decide +kernel

theorem fact2_55_60 : Memo.valid (kit.bits 2) 55 ((data2.drop 55).take 5) = true := by decide +kernel

theorem fact2_60_65 : Memo.valid (kit.bits 2) 60 ((data2.drop 60).take 5) = true := by decide +kernel

theorem fact2_65_70 : Memo.valid (kit.bits 2) 65 ((data2.drop 65).take 5) = true := by decide +kernel

theorem fact2_70_75 : Memo.valid (kit.bits 2) 70 ((data2.drop 70).take 5) = true := by decide +kernel

theorem fact2_75_80 : Memo.valid (kit.bits 2) 75 ((data2.drop 75).take 5) = true := by decide +kernel

theorem fact2_80_85 : Memo.valid (kit.bits 2) 80 ((data2.drop 80).take 5) = true := by decide +kernel

theorem fact2_85_90 : Memo.valid (kit.bits 2) 85 ((data2.drop 85).take 5) = true := by decide +kernel

theorem fact2_90_95 : Memo.valid (kit.bits 2) 90 ((data2.drop 90).take 5) = true := by decide +kernel

theorem fact2_95_100 : Memo.valid (kit.bits 2) 95 ((data2.drop 95).take 5) = true := by decide +kernel

theorem fact2_100_105 : Memo.valid (kit.bits 2) 100 ((data2.drop 100).take 5) = true := by decide +kernel

theorem fact2_105_110 : Memo.valid (kit.bits 2) 105 ((data2.drop 105).take 5) = true := by decide +kernel

theorem fact2_110_115 : Memo.valid (kit.bits 2) 110 ((data2.drop 110).take 5) = true := by decide +kernel

theorem fact2_115_120 : Memo.valid (kit.bits 2) 115 ((data2.drop 115).take 5) = true := by decide +kernel

theorem fact2_120_125 : Memo.valid (kit.bits 2) 120 ((data2.drop 120).take 5) = true := by decide +kernel

theorem fact2_125_126 : Memo.valid (kit.bits 2) 125 ((data2.drop 125).take 1) = true := by decide +kernel

theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  (Memo.valid_append (Memo.valid_append (Memo.valid_append (Memo.valid_append fact2_0_5 (Memo.valid_append fact2_5_10 fact2_10_15)) (Memo.valid_append fact2_15_20 (Memo.valid_append fact2_20_25 fact2_25_30))) (Memo.valid_append (Memo.valid_append fact2_30_35 (Memo.valid_append fact2_35_40 fact2_40_45)) (Memo.valid_append (Memo.valid_append fact2_45_50 fact2_50_55) (Memo.valid_append fact2_55_60 fact2_60_65)))) (Memo.valid_append (Memo.valid_append (Memo.valid_append fact2_65_70 (Memo.valid_append fact2_70_75 fact2_75_80)) (Memo.valid_append fact2_80_85 (Memo.valid_append fact2_85_90 fact2_90_95))) (Memo.valid_append (Memo.valid_append fact2_95_100 (Memo.valid_append fact2_100_105 fact2_105_110)) (Memo.valid_append (Memo.valid_append fact2_110_115 fact2_115_120) (Memo.valid_append fact2_120_125 fact2_125_126)))))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
