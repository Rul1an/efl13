module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Facts3Run0
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Facts3Run16
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

private theorem attachChunk {x y full : List ℕ} {i j : ℕ}
    (l : Memo.valid (kit.bits 3) i x = true)
    (r : Memo.valid (kit.bits 3) j y = true)
    (h : x ++ y = full) (k : i + x.length = j) :
    Memo.valid (kit.bits 3) i full = true := by
  subst full
  subst j
  exact Memo.valid_append l r

theorem step_2_6 : Memo.valid (kit.bits 3) 2 ((data3.drop 2).take 4) = true :=
  attachChunk fact3_2_4 fact3_4_6 rfl rfl

theorem step_0_6 : Memo.valid (kit.bits 3) 0 ((data3.drop 0).take 6) = true :=
  attachChunk fact3_0_2 step_2_6 rfl rfl

theorem step_6_10 : Memo.valid (kit.bits 3) 6 ((data3.drop 6).take 4) = true :=
  attachChunk fact3_6_8 fact3_8_10 rfl rfl

theorem step_10_14 : Memo.valid (kit.bits 3) 10 ((data3.drop 10).take 4) = true :=
  attachChunk fact3_10_12 fact3_12_14 rfl rfl

theorem step_6_14 : Memo.valid (kit.bits 3) 6 ((data3.drop 6).take 8) = true :=
  attachChunk step_6_10 step_10_14 rfl rfl

theorem step_0_14 : Memo.valid (kit.bits 3) 0 ((data3.drop 0).take 14) = true :=
  attachChunk step_0_6 step_6_14 rfl rfl

theorem step_14_18 : Memo.valid (kit.bits 3) 14 ((data3.drop 14).take 4) = true :=
  attachChunk fact3_14_16 fact3_16_18 rfl rfl

theorem step_18_22 : Memo.valid (kit.bits 3) 18 ((data3.drop 18).take 4) = true :=
  attachChunk fact3_18_20 fact3_20_22 rfl rfl

theorem step_14_22 : Memo.valid (kit.bits 3) 14 ((data3.drop 14).take 8) = true :=
  attachChunk step_14_18 step_18_22 rfl rfl

theorem step_22_26 : Memo.valid (kit.bits 3) 22 ((data3.drop 22).take 4) = true :=
  attachChunk fact3_22_24 fact3_24_26 rfl rfl

theorem step_26_30 : Memo.valid (kit.bits 3) 26 ((data3.drop 26).take 4) = true :=
  attachChunk fact3_26_28 fact3_28_30 rfl rfl

theorem step_22_30 : Memo.valid (kit.bits 3) 22 ((data3.drop 22).take 8) = true :=
  attachChunk step_22_26 step_26_30 rfl rfl

theorem step_14_30 : Memo.valid (kit.bits 3) 14 ((data3.drop 14).take 16) = true :=
  attachChunk step_14_22 step_22_30 rfl rfl

theorem step_0_30 : Memo.valid (kit.bits 3) 0 ((data3.drop 0).take 30) = true :=
  attachChunk step_0_14 step_14_30 rfl rfl

theorem step_32_36 : Memo.valid (kit.bits 3) 32 ((data3.drop 32).take 4) = true :=
  attachChunk fact3_32_34 fact3_34_36 rfl rfl

theorem step_30_36 : Memo.valid (kit.bits 3) 30 ((data3.drop 30).take 6) = true :=
  attachChunk fact3_30_32 step_32_36 rfl rfl

theorem step_36_40 : Memo.valid (kit.bits 3) 36 ((data3.drop 36).take 4) = true :=
  attachChunk fact3_36_38 fact3_38_40 rfl rfl

theorem step_40_44 : Memo.valid (kit.bits 3) 40 ((data3.drop 40).take 4) = true :=
  attachChunk fact3_40_42 fact3_42_44 rfl rfl

theorem step_36_44 : Memo.valid (kit.bits 3) 36 ((data3.drop 36).take 8) = true :=
  attachChunk step_36_40 step_40_44 rfl rfl

theorem step_30_44 : Memo.valid (kit.bits 3) 30 ((data3.drop 30).take 14) = true :=
  attachChunk step_30_36 step_36_44 rfl rfl

theorem step_44_48 : Memo.valid (kit.bits 3) 44 ((data3.drop 44).take 4) = true :=
  attachChunk fact3_44_46 fact3_46_48 rfl rfl

theorem step_48_52 : Memo.valid (kit.bits 3) 48 ((data3.drop 48).take 4) = true :=
  attachChunk fact3_48_50 fact3_50_52 rfl rfl

theorem step_44_52 : Memo.valid (kit.bits 3) 44 ((data3.drop 44).take 8) = true :=
  attachChunk step_44_48 step_48_52 rfl rfl

theorem step_52_58 : Memo.valid (kit.bits 3) 52 ((data3.drop 52).take 6) = true :=
  attachChunk fact3_52_55 fact3_55_58 rfl rfl

theorem step_58_63 : Memo.valid (kit.bits 3) 58 ((data3.drop 58).take 5) = true :=
  attachChunk fact3_58_61 fact3_61_63 rfl rfl

theorem step_52_63 : Memo.valid (kit.bits 3) 52 ((data3.drop 52).take 11) = true :=
  attachChunk step_52_58 step_58_63 rfl rfl

theorem step_44_63 : Memo.valid (kit.bits 3) 44 ((data3.drop 44).take 19) = true :=
  attachChunk step_44_52 step_52_63 rfl rfl

theorem step_30_63 : Memo.valid (kit.bits 3) 30 ((data3.drop 30).take 33) = true :=
  attachChunk step_30_44 step_44_63 rfl rfl

theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  attachChunk step_0_30 step_30_63 rfl rfl

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
