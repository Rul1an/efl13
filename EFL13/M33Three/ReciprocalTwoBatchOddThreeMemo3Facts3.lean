module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_2 : Memo.valid (bits 3) 0 ((data3.drop 0).take 2) = true := by decide +kernel

theorem fact3_2_4 : Memo.valid (bits 3) 2 ((data3.drop 2).take 2) = true := by decide +kernel

theorem fact3_4_6 : Memo.valid (bits 3) 4 ((data3.drop 4).take 2) = true := by decide +kernel

theorem fact3_6_8 : Memo.valid (bits 3) 6 ((data3.drop 6).take 2) = true := by decide +kernel

theorem fact3_8_10 : Memo.valid (bits 3) 8 ((data3.drop 8).take 2) = true := by decide +kernel

theorem fact3_10_12 : Memo.valid (bits 3) 10 ((data3.drop 10).take 2) = true := by decide +kernel

theorem fact3_12_14 : Memo.valid (bits 3) 12 ((data3.drop 12).take 2) = true := by decide +kernel

theorem fact3_14_16 : Memo.valid (bits 3) 14 ((data3.drop 14).take 2) = true := by decide +kernel

theorem fact3_16_18 : Memo.valid (bits 3) 16 ((data3.drop 16).take 2) = true := by decide +kernel

theorem fact3_18_20 : Memo.valid (bits 3) 18 ((data3.drop 18).take 2) = true := by decide +kernel

theorem fact3_20_22 : Memo.valid (bits 3) 20 ((data3.drop 20).take 2) = true := by decide +kernel

theorem fact3_22_25 : Memo.valid (bits 3) 22 ((data3.drop 22).take 3) = true := by decide +kernel

theorem fact3_25_29 : Memo.valid (bits 3) 25 ((data3.drop 25).take 4) = true := by decide +kernel

theorem fact3_29_31 : Memo.valid (bits 3) 29 ((data3.drop 29).take 2) = true := by decide +kernel

theorem fact3_31_33 : Memo.valid (bits 3) 31 ((data3.drop 31).take 2) = true := by decide +kernel

theorem fact3_33_36 : Memo.valid (bits 3) 33 ((data3.drop 33).take 3) = true := by decide +kernel

theorem fact3_36_39 : Memo.valid (bits 3) 36 ((data3.drop 36).take 3) = true := by decide +kernel

theorem fact3_39_41 : Memo.valid (bits 3) 39 ((data3.drop 39).take 2) = true := by decide +kernel

theorem fact3_41_44 : Memo.valid (bits 3) 41 ((data3.drop 41).take 3) = true := by decide +kernel

theorem fact3_44_49 : Memo.valid (bits 3) 44 ((data3.drop 44).take 5) = true := by decide +kernel

theorem fact3_49_51 : Memo.valid (bits 3) 49 ((data3.drop 49).take 2) = true := by decide +kernel

theorem fact3_51_54 : Memo.valid (bits 3) 51 ((data3.drop 51).take 3) = true := by decide +kernel

theorem fact3_54_66 : Memo.valid (bits 3) 54 ((data3.drop 54).take 12) = true := by decide +kernel

theorem fact3_66_82 : Memo.valid (bits 3) 66 ((data3.drop 66).take 16) = true := by decide +kernel

theorem fact3_82_95 : Memo.valid (bits 3) 82 ((data3.drop 82).take 13) = true := by decide +kernel

theorem fact3 : Memo.valid (bits 3) 0 data3 = true :=
  (Memo.valid_append (Memo.valid_append (Memo.valid_append (Memo.valid_append fact3_0_2 (Memo.valid_append fact3_2_4 fact3_4_6)) (Memo.valid_append fact3_6_8 (Memo.valid_append fact3_8_10 fact3_10_12))) (Memo.valid_append (Memo.valid_append fact3_12_14 (Memo.valid_append fact3_14_16 fact3_16_18)) (Memo.valid_append fact3_18_20 (Memo.valid_append fact3_20_22 fact3_22_25)))) (Memo.valid_append (Memo.valid_append (Memo.valid_append fact3_25_29 (Memo.valid_append fact3_29_31 fact3_31_33)) (Memo.valid_append fact3_33_36 (Memo.valid_append fact3_36_39 fact3_39_41))) (Memo.valid_append (Memo.valid_append fact3_41_44 (Memo.valid_append fact3_44_49 fact3_49_51)) (Memo.valid_append (Memo.valid_append fact3_51_54 fact3_54_66) (Memo.valid_append fact3_66_82 fact3_82_95)))))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
