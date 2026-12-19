module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_0_5 : Memo.valid (bits 2) 0 ((data2.drop 0).take 5) = true := by decide +kernel

theorem fact2_5_10 : Memo.valid (bits 2) 5 ((data2.drop 5).take 5) = true := by decide +kernel

theorem fact2_10_15 : Memo.valid (bits 2) 10 ((data2.drop 10).take 5) = true := by decide +kernel

theorem fact2_15_20 : Memo.valid (bits 2) 15 ((data2.drop 15).take 5) = true := by decide +kernel

theorem fact2_20_27 : Memo.valid (bits 2) 20 ((data2.drop 20).take 7) = true := by decide +kernel

theorem fact2_27_32 : Memo.valid (bits 2) 27 ((data2.drop 27).take 5) = true := by decide +kernel

theorem fact2_32_37 : Memo.valid (bits 2) 32 ((data2.drop 32).take 5) = true := by decide +kernel

theorem fact2_37_42 : Memo.valid (bits 2) 37 ((data2.drop 37).take 5) = true := by decide +kernel

theorem fact2_42_47 : Memo.valid (bits 2) 42 ((data2.drop 42).take 5) = true := by decide +kernel

theorem fact2_47_52 : Memo.valid (bits 2) 47 ((data2.drop 47).take 5) = true := by decide +kernel

theorem fact2_52_57 : Memo.valid (bits 2) 52 ((data2.drop 52).take 5) = true := by decide +kernel

theorem fact2_57_64 : Memo.valid (bits 2) 57 ((data2.drop 57).take 7) = true := by decide +kernel

theorem fact2_64_70 : Memo.valid (bits 2) 64 ((data2.drop 64).take 6) = true := by decide +kernel

theorem fact2_70_75 : Memo.valid (bits 2) 70 ((data2.drop 70).take 5) = true := by decide +kernel

theorem fact2_75_80 : Memo.valid (bits 2) 75 ((data2.drop 75).take 5) = true := by decide +kernel

theorem fact2_80_85 : Memo.valid (bits 2) 80 ((data2.drop 80).take 5) = true := by decide +kernel

theorem fact2_85_90 : Memo.valid (bits 2) 85 ((data2.drop 85).take 5) = true := by decide +kernel

theorem fact2_90_95 : Memo.valid (bits 2) 90 ((data2.drop 90).take 5) = true := by decide +kernel

theorem fact2_95_96 : Memo.valid (bits 2) 95 ((data2.drop 95).take 1) = true := by decide +kernel

theorem fact2 : Memo.valid (bits 2) 0 data2 = true :=
  (Memo.valid_append (Memo.valid_append (Memo.valid_append (Memo.valid_append fact2_0_5 fact2_5_10) (Memo.valid_append fact2_10_15 fact2_15_20)) (Memo.valid_append (Memo.valid_append fact2_20_27 fact2_27_32) (Memo.valid_append fact2_32_37 (Memo.valid_append fact2_37_42 fact2_42_47)))) (Memo.valid_append (Memo.valid_append (Memo.valid_append fact2_47_52 fact2_52_57) (Memo.valid_append fact2_57_64 (Memo.valid_append fact2_64_70 fact2_70_75))) (Memo.valid_append (Memo.valid_append fact2_75_80 fact2_80_85) (Memo.valid_append fact2_85_90 (Memo.valid_append fact2_90_95 fact2_95_96)))))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
