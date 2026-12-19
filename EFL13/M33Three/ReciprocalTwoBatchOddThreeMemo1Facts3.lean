module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Facts3Run0
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Facts3Run16
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Facts3Run32
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Facts3Run48
@[expose] public section
namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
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

theorem step_16_20 : Memo.valid (kit.bits 3) 16 ((data3.drop 16).take 4) = true :=
  attachChunk fact3_16_18 fact3_18_20 rfl rfl

theorem step_14_20 : Memo.valid (kit.bits 3) 14 ((data3.drop 14).take 6) = true :=
  attachChunk fact3_14_16 step_16_20 rfl rfl

theorem step_20_24 : Memo.valid (kit.bits 3) 20 ((data3.drop 20).take 4) = true :=
  attachChunk fact3_20_22 fact3_22_24 rfl rfl

theorem step_24_28 : Memo.valid (kit.bits 3) 24 ((data3.drop 24).take 4) = true :=
  attachChunk fact3_24_26 fact3_26_28 rfl rfl

theorem step_20_28 : Memo.valid (kit.bits 3) 20 ((data3.drop 20).take 8) = true :=
  attachChunk step_20_24 step_24_28 rfl rfl

theorem step_14_28 : Memo.valid (kit.bits 3) 14 ((data3.drop 14).take 14) = true :=
  attachChunk step_14_20 step_20_28 rfl rfl

theorem step_0_28 : Memo.valid (kit.bits 3) 0 ((data3.drop 0).take 28) = true :=
  attachChunk step_0_14 step_14_28 rfl rfl

theorem step_30_34 : Memo.valid (kit.bits 3) 30 ((data3.drop 30).take 4) = true :=
  attachChunk fact3_30_32 fact3_32_34 rfl rfl

theorem step_28_34 : Memo.valid (kit.bits 3) 28 ((data3.drop 28).take 6) = true :=
  attachChunk fact3_28_30 step_30_34 rfl rfl

theorem step_34_38 : Memo.valid (kit.bits 3) 34 ((data3.drop 34).take 4) = true :=
  attachChunk fact3_34_36 fact3_36_38 rfl rfl

theorem step_38_42 : Memo.valid (kit.bits 3) 38 ((data3.drop 38).take 4) = true :=
  attachChunk fact3_38_40 fact3_40_42 rfl rfl

theorem step_34_42 : Memo.valid (kit.bits 3) 34 ((data3.drop 34).take 8) = true :=
  attachChunk step_34_38 step_38_42 rfl rfl

theorem step_28_42 : Memo.valid (kit.bits 3) 28 ((data3.drop 28).take 14) = true :=
  attachChunk step_28_34 step_34_42 rfl rfl

theorem step_44_48 : Memo.valid (kit.bits 3) 44 ((data3.drop 44).take 4) = true :=
  attachChunk fact3_44_46 fact3_46_48 rfl rfl

theorem step_42_48 : Memo.valid (kit.bits 3) 42 ((data3.drop 42).take 6) = true :=
  attachChunk fact3_42_44 step_44_48 rfl rfl

theorem step_48_52 : Memo.valid (kit.bits 3) 48 ((data3.drop 48).take 4) = true :=
  attachChunk fact3_48_50 fact3_50_52 rfl rfl

theorem step_52_56 : Memo.valid (kit.bits 3) 52 ((data3.drop 52).take 4) = true :=
  attachChunk fact3_52_54 fact3_54_56 rfl rfl

theorem step_48_56 : Memo.valid (kit.bits 3) 48 ((data3.drop 48).take 8) = true :=
  attachChunk step_48_52 step_52_56 rfl rfl

theorem step_42_56 : Memo.valid (kit.bits 3) 42 ((data3.drop 42).take 14) = true :=
  attachChunk step_42_48 step_48_56 rfl rfl

theorem step_28_56 : Memo.valid (kit.bits 3) 28 ((data3.drop 28).take 28) = true :=
  attachChunk step_28_42 step_42_56 rfl rfl

theorem step_0_56 : Memo.valid (kit.bits 3) 0 ((data3.drop 0).take 56) = true :=
  attachChunk step_0_28 step_28_56 rfl rfl

theorem step_58_62 : Memo.valid (kit.bits 3) 58 ((data3.drop 58).take 4) = true :=
  attachChunk fact3_58_60 fact3_60_62 rfl rfl

theorem step_56_62 : Memo.valid (kit.bits 3) 56 ((data3.drop 56).take 6) = true :=
  attachChunk fact3_56_58 step_58_62 rfl rfl

theorem step_62_66 : Memo.valid (kit.bits 3) 62 ((data3.drop 62).take 4) = true :=
  attachChunk fact3_62_64 fact3_64_66 rfl rfl

theorem step_66_70 : Memo.valid (kit.bits 3) 66 ((data3.drop 66).take 4) = true :=
  attachChunk fact3_66_68 fact3_68_70 rfl rfl

theorem step_62_70 : Memo.valid (kit.bits 3) 62 ((data3.drop 62).take 8) = true :=
  attachChunk step_62_66 step_66_70 rfl rfl

theorem step_56_70 : Memo.valid (kit.bits 3) 56 ((data3.drop 56).take 14) = true :=
  attachChunk step_56_62 step_62_70 rfl rfl

theorem step_72_76 : Memo.valid (kit.bits 3) 72 ((data3.drop 72).take 4) = true :=
  attachChunk fact3_72_74 fact3_74_76 rfl rfl

theorem step_70_76 : Memo.valid (kit.bits 3) 70 ((data3.drop 70).take 6) = true :=
  attachChunk fact3_70_72 step_72_76 rfl rfl

theorem step_76_80 : Memo.valid (kit.bits 3) 76 ((data3.drop 76).take 4) = true :=
  attachChunk fact3_76_78 fact3_78_80 rfl rfl

theorem step_80_85 : Memo.valid (kit.bits 3) 80 ((data3.drop 80).take 5) = true :=
  attachChunk fact3_80_82 fact3_82_85 rfl rfl

theorem step_76_85 : Memo.valid (kit.bits 3) 76 ((data3.drop 76).take 9) = true :=
  attachChunk step_76_80 step_80_85 rfl rfl

theorem step_70_85 : Memo.valid (kit.bits 3) 70 ((data3.drop 70).take 15) = true :=
  attachChunk step_70_76 step_76_85 rfl rfl

theorem step_56_85 : Memo.valid (kit.bits 3) 56 ((data3.drop 56).take 29) = true :=
  attachChunk step_56_70 step_70_85 rfl rfl

theorem step_88_92 : Memo.valid (kit.bits 3) 88 ((data3.drop 88).take 4) = true :=
  attachChunk fact3_88_90 fact3_90_92 rfl rfl

theorem step_85_92 : Memo.valid (kit.bits 3) 85 ((data3.drop 85).take 7) = true :=
  attachChunk fact3_85_88 step_88_92 rfl rfl

theorem step_92_97 : Memo.valid (kit.bits 3) 92 ((data3.drop 92).take 5) = true :=
  attachChunk fact3_92_94 fact3_94_97 rfl rfl

theorem step_97_104 : Memo.valid (kit.bits 3) 97 ((data3.drop 97).take 7) = true :=
  attachChunk fact3_97_100 fact3_100_104 rfl rfl

theorem step_92_104 : Memo.valid (kit.bits 3) 92 ((data3.drop 92).take 12) = true :=
  attachChunk step_92_97 step_97_104 rfl rfl

theorem step_85_104 : Memo.valid (kit.bits 3) 85 ((data3.drop 85).take 19) = true :=
  attachChunk step_85_92 step_92_104 rfl rfl

theorem step_104_111 : Memo.valid (kit.bits 3) 104 ((data3.drop 104).take 7) = true :=
  attachChunk fact3_104_107 fact3_107_111 rfl rfl

theorem step_111_115 : Memo.valid (kit.bits 3) 111 ((data3.drop 111).take 4) = true :=
  attachChunk fact3_111_113 fact3_113_115 rfl rfl

theorem step_104_115 : Memo.valid (kit.bits 3) 104 ((data3.drop 104).take 11) = true :=
  attachChunk step_104_111 step_111_115 rfl rfl

theorem step_115_119 : Memo.valid (kit.bits 3) 115 ((data3.drop 115).take 4) = true :=
  attachChunk fact3_115_117 fact3_117_119 rfl rfl

theorem step_119_125 : Memo.valid (kit.bits 3) 119 ((data3.drop 119).take 6) = true :=
  attachChunk fact3_119_122 fact3_122_125 rfl rfl

theorem step_115_125 : Memo.valid (kit.bits 3) 115 ((data3.drop 115).take 10) = true :=
  attachChunk step_115_119 step_119_125 rfl rfl

theorem step_104_125 : Memo.valid (kit.bits 3) 104 ((data3.drop 104).take 21) = true :=
  attachChunk step_104_115 step_115_125 rfl rfl

theorem step_85_125 : Memo.valid (kit.bits 3) 85 ((data3.drop 85).take 40) = true :=
  attachChunk step_85_104 step_104_125 rfl rfl

theorem step_56_125 : Memo.valid (kit.bits 3) 56 ((data3.drop 56).take 69) = true :=
  attachChunk step_56_85 step_85_125 rfl rfl

theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  attachChunk step_0_56 step_56_125 rfl rfl

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
