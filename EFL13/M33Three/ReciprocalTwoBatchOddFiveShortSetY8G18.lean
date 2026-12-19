module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY8G3
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY8G12
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY8G15
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_120_0_10 : part kit data 3 1 0 [96, 144, 260] (win p33_120 0 10) 862718293348820473429344482784628181556388621521298319395315527974911 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_120 : [[96, 144, 260]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_120) (n:=10) (by decide +kernel) block3310_120_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_120Unit : (win reps3 120 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 120 1 = [[96, 144, 260]] by decide +kernel]
  exact head3310_120

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book3310Join_1_3 : (win reps3 1 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head3310_1Unit head3310_2Unit
theorem book3310Join_0_3 : (win reps3 0 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head3310_0Unit book3310Join_1_3
theorem book3310Join_3_5 : (win reps3 3 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head3310_3Unit head3310_4Unit
theorem book3310Join_5_7 : (win reps3 5 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head3310_5Unit head3310_6Unit
theorem book3310Join_3_7 : (win reps3 3 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book3310Join_3_5 book3310Join_5_7
theorem book3310Join_0_7 : (win reps3 0 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book3310Join_0_3 book3310Join_3_7
theorem book3310Join_7_9 : (win reps3 7 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=1) (m:=1) head3310_7Unit head3310_8Unit
theorem book3310Join_9_11 : (win reps3 9 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head3310_9Unit head3310_10Unit
theorem book3310Join_7_11 : (win reps3 7 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=2) (m:=2) book3310Join_7_9 book3310Join_9_11
theorem book3310Join_11_13 : (win reps3 11 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=11) (n:=1) (m:=1) head3310_11Unit head3310_12Unit
theorem book3310Join_13_15 : (win reps3 13 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=13) (n:=1) (m:=1) head3310_13Unit head3310_14Unit
theorem book3310Join_11_15 : (win reps3 11 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=11) (n:=2) (m:=2) book3310Join_11_13 book3310Join_13_15
theorem book3310Join_7_15 : (win reps3 7 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=7) (n:=4) (m:=4) book3310Join_7_11 book3310Join_11_15
theorem book3310Join_0_15 : (win reps3 0 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=7) (m:=8) book3310Join_0_7 book3310Join_7_15
theorem book3310Join_16_18 : (win reps3 16 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=16) (n:=1) (m:=1) head3310_16Unit head3310_17Unit
theorem book3310Join_15_18 : (win reps3 15 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=15) (n:=1) (m:=2) head3310_15Unit book3310Join_16_18
theorem book3310Join_18_20 : (win reps3 18 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=18) (n:=1) (m:=1) head3310_18Unit head3310_19Unit
theorem book3310Join_20_22 : (win reps3 20 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=20) (n:=1) (m:=1) head3310_20Unit head3310_21Unit
theorem book3310Join_18_22 : (win reps3 18 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=18) (n:=2) (m:=2) book3310Join_18_20 book3310Join_20_22
theorem book3310Join_15_22 : (win reps3 15 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=15) (n:=3) (m:=4) book3310Join_15_18 book3310Join_18_22
theorem book3310Join_22_24 : (win reps3 22 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=22) (n:=1) (m:=1) head3310_22Unit head3310_23Unit
theorem book3310Join_24_26 : (win reps3 24 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=24) (n:=1) (m:=1) head3310_24Unit head3310_25Unit
theorem book3310Join_22_26 : (win reps3 22 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=22) (n:=2) (m:=2) book3310Join_22_24 book3310Join_24_26
theorem book3310Join_26_28 : (win reps3 26 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=26) (n:=1) (m:=1) head3310_26Unit head3310_27Unit
theorem book3310Join_28_30 : (win reps3 28 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=28) (n:=1) (m:=1) head3310_28Unit head3310_29Unit
theorem book3310Join_26_30 : (win reps3 26 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=26) (n:=2) (m:=2) book3310Join_26_28 book3310Join_28_30
theorem book3310Join_22_30 : (win reps3 22 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=22) (n:=4) (m:=4) book3310Join_22_26 book3310Join_26_30
theorem book3310Join_15_30 : (win reps3 15 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=15) (n:=7) (m:=8) book3310Join_15_22 book3310Join_22_30
theorem book3310Join_0_30 : (win reps3 0 30).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=15) (m:=15) book3310Join_0_15 book3310Join_15_30
theorem book3310Join_31_33 : (win reps3 31 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=31) (n:=1) (m:=1) head3310_31Unit head3310_32Unit
theorem book3310Join_30_33 : (win reps3 30 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=1) (m:=2) head3310_30Unit book3310Join_31_33
theorem book3310Join_33_35 : (win reps3 33 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=33) (n:=1) (m:=1) head3310_33Unit head3310_34Unit
theorem book3310Join_35_37 : (win reps3 35 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=35) (n:=1) (m:=1) head3310_35Unit head3310_36Unit
theorem book3310Join_33_37 : (win reps3 33 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=33) (n:=2) (m:=2) book3310Join_33_35 book3310Join_35_37
theorem book3310Join_30_37 : (win reps3 30 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=3) (m:=4) book3310Join_30_33 book3310Join_33_37
theorem book3310Join_37_39 : (win reps3 37 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=1) (m:=1) head3310_37Unit head3310_38Unit
theorem book3310Join_39_41 : (win reps3 39 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=39) (n:=1) (m:=1) head3310_39Unit head3310_40Unit
theorem book3310Join_37_41 : (win reps3 37 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=2) (m:=2) book3310Join_37_39 book3310Join_39_41
theorem book3310Join_41_43 : (win reps3 41 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=1) (m:=1) head3310_41Unit head3310_42Unit
theorem book3310Join_43_45 : (win reps3 43 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=43) (n:=1) (m:=1) head3310_43Unit head3310_44Unit
theorem book3310Join_41_45 : (win reps3 41 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=41) (n:=2) (m:=2) book3310Join_41_43 book3310Join_43_45
theorem book3310Join_37_45 : (win reps3 37 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=37) (n:=4) (m:=4) book3310Join_37_41 book3310Join_41_45
theorem book3310Join_30_45 : (win reps3 30 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=7) (m:=8) book3310Join_30_37 book3310Join_37_45
theorem book3310Join_46_48 : (win reps3 46 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=46) (n:=1) (m:=1) head3310_46Unit head3310_47Unit
theorem book3310Join_45_48 : (win reps3 45 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=45) (n:=1) (m:=2) head3310_45Unit book3310Join_46_48
theorem book3310Join_48_50 : (win reps3 48 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=48) (n:=1) (m:=1) head3310_48Unit head3310_49Unit
theorem book3310Join_50_52 : (win reps3 50 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=50) (n:=1) (m:=1) head3310_50Unit head3310_51Unit
theorem book3310Join_48_52 : (win reps3 48 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=48) (n:=2) (m:=2) book3310Join_48_50 book3310Join_50_52
theorem book3310Join_45_52 : (win reps3 45 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=45) (n:=3) (m:=4) book3310Join_45_48 book3310Join_48_52
theorem book3310Join_52_54 : (win reps3 52 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=52) (n:=1) (m:=1) head3310_52Unit head3310_53Unit
theorem book3310Join_54_56 : (win reps3 54 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=54) (n:=1) (m:=1) head3310_54Unit head3310_55Unit
theorem book3310Join_52_56 : (win reps3 52 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=52) (n:=2) (m:=2) book3310Join_52_54 book3310Join_54_56
theorem book3310Join_56_58 : (win reps3 56 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=56) (n:=1) (m:=1) head3310_56Unit head3310_57Unit
theorem book3310Join_58_60 : (win reps3 58 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=58) (n:=1) (m:=1) head3310_58Unit head3310_59Unit
theorem book3310Join_56_60 : (win reps3 56 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=56) (n:=2) (m:=2) book3310Join_56_58 book3310Join_58_60
theorem book3310Join_52_60 : (win reps3 52 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=52) (n:=4) (m:=4) book3310Join_52_56 book3310Join_56_60
theorem book3310Join_45_60 : (win reps3 45 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=45) (n:=7) (m:=8) book3310Join_45_52 book3310Join_52_60
theorem book3310Join_30_60 : (win reps3 30 30).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=30) (n:=15) (m:=15) book3310Join_30_45 book3310Join_45_60
theorem book3310Join_0_60 : (win reps3 0 60).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=30) (m:=30) book3310Join_0_30 book3310Join_30_60
theorem book3310Join_61_63 : (win reps3 61 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=61) (n:=1) (m:=1) head3310_61Unit head3310_62Unit
theorem book3310Join_60_63 : (win reps3 60 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=60) (n:=1) (m:=2) head3310_60Unit book3310Join_61_63
theorem book3310Join_63_65 : (win reps3 63 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=63) (n:=1) (m:=1) head3310_63Unit head3310_64Unit
theorem book3310Join_65_67 : (win reps3 65 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=65) (n:=1) (m:=1) head3310_65Unit head3310_66Unit
theorem book3310Join_63_67 : (win reps3 63 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=63) (n:=2) (m:=2) book3310Join_63_65 book3310Join_65_67
theorem book3310Join_60_67 : (win reps3 60 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=60) (n:=3) (m:=4) book3310Join_60_63 book3310Join_63_67
theorem book3310Join_67_69 : (win reps3 67 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=67) (n:=1) (m:=1) head3310_67Unit head3310_68Unit
theorem book3310Join_69_71 : (win reps3 69 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=69) (n:=1) (m:=1) head3310_69Unit head3310_70Unit
theorem book3310Join_67_71 : (win reps3 67 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=67) (n:=2) (m:=2) book3310Join_67_69 book3310Join_69_71
theorem book3310Join_71_73 : (win reps3 71 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=71) (n:=1) (m:=1) head3310_71Unit head3310_72Unit
theorem book3310Join_73_75 : (win reps3 73 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=73) (n:=1) (m:=1) head3310_73Unit head3310_74Unit
theorem book3310Join_71_75 : (win reps3 71 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=71) (n:=2) (m:=2) book3310Join_71_73 book3310Join_73_75
theorem book3310Join_67_75 : (win reps3 67 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=67) (n:=4) (m:=4) book3310Join_67_71 book3310Join_71_75
theorem book3310Join_60_75 : (win reps3 60 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=60) (n:=7) (m:=8) book3310Join_60_67 book3310Join_67_75
theorem book3310Join_76_78 : (win reps3 76 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=76) (n:=1) (m:=1) head3310_76Unit head3310_77Unit
theorem book3310Join_75_78 : (win reps3 75 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=75) (n:=1) (m:=2) head3310_75Unit book3310Join_76_78
theorem book3310Join_78_80 : (win reps3 78 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=78) (n:=1) (m:=1) head3310_78Unit head3310_79Unit
theorem book3310Join_80_82 : (win reps3 80 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=80) (n:=1) (m:=1) head3310_80Unit head3310_81Unit
theorem book3310Join_78_82 : (win reps3 78 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=78) (n:=2) (m:=2) book3310Join_78_80 book3310Join_80_82
theorem book3310Join_75_82 : (win reps3 75 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=75) (n:=3) (m:=4) book3310Join_75_78 book3310Join_78_82
theorem book3310Join_82_84 : (win reps3 82 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=82) (n:=1) (m:=1) head3310_82Unit head3310_83Unit
theorem book3310Join_84_86 : (win reps3 84 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=84) (n:=1) (m:=1) head3310_84Unit head3310_85Unit
theorem book3310Join_82_86 : (win reps3 82 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=82) (n:=2) (m:=2) book3310Join_82_84 book3310Join_84_86
theorem book3310Join_86_88 : (win reps3 86 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=86) (n:=1) (m:=1) head3310_86Unit head3310_87Unit
theorem book3310Join_88_90 : (win reps3 88 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=88) (n:=1) (m:=1) head3310_88Unit head3310_89Unit
theorem book3310Join_86_90 : (win reps3 86 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=86) (n:=2) (m:=2) book3310Join_86_88 book3310Join_88_90
theorem book3310Join_82_90 : (win reps3 82 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=82) (n:=4) (m:=4) book3310Join_82_86 book3310Join_86_90
theorem book3310Join_75_90 : (win reps3 75 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=75) (n:=7) (m:=8) book3310Join_75_82 book3310Join_82_90
theorem book3310Join_60_90 : (win reps3 60 30).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=60) (n:=15) (m:=15) book3310Join_60_75 book3310Join_75_90
theorem book3310Join_91_93 : (win reps3 91 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=91) (n:=1) (m:=1) head3310_91Unit head3310_92Unit
theorem book3310Join_90_93 : (win reps3 90 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=90) (n:=1) (m:=2) head3310_90Unit book3310Join_91_93
theorem book3310Join_93_95 : (win reps3 93 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=93) (n:=1) (m:=1) head3310_93Unit head3310_94Unit
theorem book3310Join_95_97 : (win reps3 95 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=95) (n:=1) (m:=1) head3310_95Unit head3310_96Unit
theorem book3310Join_93_97 : (win reps3 93 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=93) (n:=2) (m:=2) book3310Join_93_95 book3310Join_95_97
theorem book3310Join_90_97 : (win reps3 90 7).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=90) (n:=3) (m:=4) book3310Join_90_93 book3310Join_93_97
theorem book3310Join_97_99 : (win reps3 97 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=97) (n:=1) (m:=1) head3310_97Unit head3310_98Unit
theorem book3310Join_99_101 : (win reps3 99 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=99) (n:=1) (m:=1) head3310_99Unit head3310_100Unit
theorem book3310Join_97_101 : (win reps3 97 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=97) (n:=2) (m:=2) book3310Join_97_99 book3310Join_99_101
theorem book3310Join_101_103 : (win reps3 101 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=101) (n:=1) (m:=1) head3310_101Unit head3310_102Unit
theorem book3310Join_103_105 : (win reps3 103 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=103) (n:=1) (m:=1) head3310_103Unit head3310_104Unit
theorem book3310Join_101_105 : (win reps3 101 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=101) (n:=2) (m:=2) book3310Join_101_103 book3310Join_103_105
theorem book3310Join_97_105 : (win reps3 97 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=97) (n:=4) (m:=4) book3310Join_97_101 book3310Join_101_105
theorem book3310Join_90_105 : (win reps3 90 15).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=90) (n:=7) (m:=8) book3310Join_90_97 book3310Join_97_105
theorem book3310Join_105_107 : (win reps3 105 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=105) (n:=1) (m:=1) head3310_105Unit head3310_106Unit
theorem book3310Join_107_109 : (win reps3 107 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=107) (n:=1) (m:=1) head3310_107Unit head3310_108Unit
theorem book3310Join_105_109 : (win reps3 105 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=105) (n:=2) (m:=2) book3310Join_105_107 book3310Join_107_109
theorem book3310Join_109_111 : (win reps3 109 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=109) (n:=1) (m:=1) head3310_109Unit head3310_110Unit
theorem book3310Join_111_113 : (win reps3 111 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=111) (n:=1) (m:=1) head3310_111Unit head3310_112Unit
theorem book3310Join_109_113 : (win reps3 109 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=109) (n:=2) (m:=2) book3310Join_109_111 book3310Join_111_113
theorem book3310Join_105_113 : (win reps3 105 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=105) (n:=4) (m:=4) book3310Join_105_109 book3310Join_109_113
theorem book3310Join_113_115 : (win reps3 113 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=113) (n:=1) (m:=1) head3310_113Unit head3310_114Unit
theorem book3310Join_115_117 : (win reps3 115 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=115) (n:=1) (m:=1) head3310_115Unit head3310_116Unit
theorem book3310Join_113_117 : (win reps3 113 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=113) (n:=2) (m:=2) book3310Join_113_115 book3310Join_115_117
theorem book3310Join_117_119 : (win reps3 117 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=117) (n:=1) (m:=1) head3310_117Unit head3310_118Unit
theorem book3310Join_119_121 : (win reps3 119 2).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=119) (n:=1) (m:=1) head3310_119Unit head3310_120Unit
theorem book3310Join_117_121 : (win reps3 117 4).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=117) (n:=2) (m:=2) book3310Join_117_119 book3310Join_119_121
theorem book3310Join_113_121 : (win reps3 113 8).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=113) (n:=4) (m:=4) book3310Join_113_117 book3310Join_117_121
theorem book3310Join_105_121 : (win reps3 105 16).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=105) (n:=8) (m:=8) book3310Join_105_113 book3310Join_113_121
theorem book3310Join_90_121 : (win reps3 90 31).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=90) (n:=15) (m:=16) book3310Join_90_105 book3310Join_105_121
theorem book3310Join_60_121 : (win reps3 60 61).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=60) (n:=30) (m:=31) book3310Join_60_90 book3310Join_90_121
theorem book3310Join_0_121 : (win reps3 0 121).all (rowCheck kit data bundle 3 3 1 0) = true :=
  splitAll (i:=0) (n:=60) (m:=61) book3310Join_0_60 book3310Join_60_121
theorem book3310 : (kit.heads 3).all (rowCheck kit data bundle 3 3 1 0) = true :=
  endAll (xs:=reps3) (n:=121) (by decide +kernel) book3310Join_0_121

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_0_0_7 : part kit data 2 2 0 [3, 12, 96] (win p32_0 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_0 : [[3, 12, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_0) (n:=7) (by decide +kernel) block3220_0_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 0 1 = [[3, 12, 96]] by decide +kernel]
  exact head3220_0
theorem block3220_1_0_10 : part kit data 2 2 0 [3, 12, 192] (win p32_1 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_1 : [[3, 12, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_1) (n:=10) (by decide +kernel) block3220_1_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 1 1 = [[3, 12, 192]] by decide +kernel]
  exact head3220_1
theorem block3220_2_0_9 : part kit data 2 2 0 [3, 24, 36] (win p32_2 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_2 : [[3, 24, 36]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_2) (n:=9) (by decide +kernel) block3220_2_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 2 1 = [[3, 24, 36]] by decide +kernel]
  exact head3220_2
theorem block3220_3_0_9 : part kit data 2 2 0 [3, 24, 96] (win p32_3 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_3 : [[3, 24, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_3) (n:=9) (by decide +kernel) block3220_3_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 3 1 = [[3, 24, 96]] by decide +kernel]
  exact head3220_3
theorem block3220_4_0_8 : part kit data 2 2 0 [3, 24, 132] (win p32_4 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_4 : [[3, 24, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_4) (n:=8) (by decide +kernel) block3220_4_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 4 1 = [[3, 24, 132]] by decide +kernel]
  exact head3220_4
theorem block3220_5_0_7 : part kit data 2 2 0 [3, 24, 192] (win p32_5 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_5 : [[3, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_5) (n:=7) (by decide +kernel) block3220_5_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 5 1 = [[3, 24, 192]] by decide +kernel]
  exact head3220_5
theorem block3220_6_0_8 : part kit data 2 2 0 [3, 24, 260] (win p32_6 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_6 : [[3, 24, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_6) (n:=8) (by decide +kernel) block3220_6_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 6 1 = [[3, 24, 260]] by decide +kernel]
  exact head3220_6
theorem block3220_7_0_7 : part kit data 2 2 0 [3, 72, 132] (win p32_7 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_7 : [[3, 72, 132]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_7) (n:=7) (by decide +kernel) block3220_7_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 7 1 = [[3, 72, 132]] by decide +kernel]
  exact head3220_7

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_8_0_7 : part kit data 2 2 0 [3, 72, 144] (win p32_8 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_8 : [[3, 72, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_8) (n:=7) (by decide +kernel) block3220_8_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_8Unit : (win reps3 8 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 8 1 = [[3, 72, 144]] by decide +kernel]
  exact head3220_8
theorem block3220_9_0_11 : part kit data 2 2 0 [3, 72, 260] (win p32_9 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_9 : [[3, 72, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_9) (n:=11) (by decide +kernel) block3220_9_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_9Unit : (win reps3 9 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 9 1 = [[3, 72, 260]] by decide +kernel]
  exact head3220_9
theorem block3220_10_0_7 : part kit data 2 2 0 [3, 96, 144] (win p32_10 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_10 : [[3, 96, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_10) (n:=7) (by decide +kernel) block3220_10_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_10Unit : (win reps3 10 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 10 1 = [[3, 96, 144]] by decide +kernel]
  exact head3220_10
theorem block3220_11_0_7 : part kit data 2 2 0 [3, 96, 260] (win p32_11 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_11 : [[3, 96, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_11) (n:=7) (by decide +kernel) block3220_11_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_11Unit : (win reps3 11 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 11 1 = [[3, 96, 260]] by decide +kernel]
  exact head3220_11
theorem block3220_12_0_9 : part kit data 2 2 0 [3, 96, 264] (win p32_12 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_12 : [[3, 96, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_12) (n:=9) (by decide +kernel) block3220_12_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_12Unit : (win reps3 12 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 12 1 = [[3, 96, 264]] by decide +kernel]
  exact head3220_12
theorem block3220_13_0_11 : part kit data 2 2 0 [3, 192, 260] (win p32_13 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_13 : [[3, 192, 260]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_13) (n:=11) (by decide +kernel) block3220_13_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_13Unit : (win reps3 13 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 13 1 = [[3, 192, 260]] by decide +kernel]
  exact head3220_13
theorem block3220_14_0_12 : part kit data 2 2 0 [5, 10, 96] (win p32_14 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_14 : [[5, 10, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_14) (n:=12) (by decide +kernel) block3220_14_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_14Unit : (win reps3 14 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 14 1 = [[5, 10, 96]] by decide +kernel]
  exact head3220_14
theorem block3220_15_0_15 : part kit data 2 2 0 [5, 10, 192] (win p32_15 0 15) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_15 : [[5, 10, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_15) (n:=15) (by decide +kernel) block3220_15_0_15) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_15Unit : (win reps3 15 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 15 1 = [[5, 10, 192]] by decide +kernel]
  exact head3220_15

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_16_0_12 : part kit data 2 2 0 [5, 18, 72] (win p32_16 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_16 : [[5, 18, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_16) (n:=12) (by decide +kernel) block3220_16_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_16Unit : (win reps3 16 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 16 1 = [[5, 18, 72]] by decide +kernel]
  exact head3220_16
theorem block3220_17_0_8 : part kit data 2 2 0 [5, 18, 96] (win p32_17 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_17 : [[5, 18, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_17) (n:=8) (by decide +kernel) block3220_17_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_17Unit : (win reps3 17 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 17 1 = [[5, 18, 96]] by decide +kernel]
  exact head3220_17
theorem block3220_18_0_11 : part kit data 2 2 0 [5, 18, 192] (win p32_18 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_18 : [[5, 18, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_18) (n:=11) (by decide +kernel) block3220_18_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_18Unit : (win reps3 18 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 18 1 = [[5, 18, 192]] by decide +kernel]
  exact head3220_18
theorem block3220_19_0_7 : part kit data 2 2 0 [5, 18, 264] (win p32_19 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_19 : [[5, 18, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_19) (n:=7) (by decide +kernel) block3220_19_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_19Unit : (win reps3 19 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 19 1 = [[5, 18, 264]] by decide +kernel]
  exact head3220_19
theorem block3220_20_0_9 : part kit data 2 2 0 [5, 24, 34] (win p32_20 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_20 : [[5, 24, 34]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_20) (n:=9) (by decide +kernel) block3220_20_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_20Unit : (win reps3 20 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 20 1 = [[5, 24, 34]] by decide +kernel]
  exact head3220_20
theorem block3220_21_0_9 : part kit data 2 2 0 [5, 24, 66] (win p32_21 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_21 : [[5, 24, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_21) (n:=9) (by decide +kernel) block3220_21_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_21Unit : (win reps3 21 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 21 1 = [[5, 24, 66]] by decide +kernel]
  exact head3220_21
theorem block3220_22_0_11 : part kit data 2 2 0 [5, 24, 96] (win p32_22 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_22 : [[5, 24, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_22) (n:=11) (by decide +kernel) block3220_22_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_22Unit : (win reps3 22 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 22 1 = [[5, 24, 96]] by decide +kernel]
  exact head3220_22
theorem block3220_23_0_9 : part kit data 2 2 0 [5, 24, 192] (win p32_23 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_23 : [[5, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_23) (n:=9) (by decide +kernel) block3220_23_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_23Unit : (win reps3 23 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 23 1 = [[5, 24, 192]] by decide +kernel]
  exact head3220_23

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_24_0_8 : part kit data 2 2 0 [5, 34, 72] (win p32_24 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_24 : [[5, 34, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_24) (n:=8) (by decide +kernel) block3220_24_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_24Unit : (win reps3 24 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 24 1 = [[5, 34, 72]] by decide +kernel]
  exact head3220_24
theorem block3220_25_0_9 : part kit data 2 2 0 [5, 34, 144] (win p32_25 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_25 : [[5, 34, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_25) (n:=9) (by decide +kernel) block3220_25_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_25Unit : (win reps3 25 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 25 1 = [[5, 34, 144]] by decide +kernel]
  exact head3220_25
theorem block3220_26_0_10 : part kit data 2 2 0 [5, 34, 192] (win p32_26 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_26 : [[5, 34, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_26) (n:=10) (by decide +kernel) block3220_26_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_26Unit : (win reps3 26 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 26 1 = [[5, 34, 192]] by decide +kernel]
  exact head3220_26
theorem block3220_27_0_8 : part kit data 2 2 0 [5, 34, 264] (win p32_27 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_27 : [[5, 34, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_27) (n:=8) (by decide +kernel) block3220_27_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_27Unit : (win reps3 27 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 27 1 = [[5, 34, 264]] by decide +kernel]
  exact head3220_27
theorem block3220_28_0_10 : part kit data 2 2 0 [5, 66, 144] (win p32_28 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_28 : [[5, 66, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_28) (n:=10) (by decide +kernel) block3220_28_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_28Unit : (win reps3 28 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 28 1 = [[5, 66, 144]] by decide +kernel]
  exact head3220_28
theorem block3220_29_0_9 : part kit data 2 2 0 [5, 66, 264] (win p32_29 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_29 : [[5, 66, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_29) (n:=9) (by decide +kernel) block3220_29_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_29Unit : (win reps3 29 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 29 1 = [[5, 66, 264]] by decide +kernel]
  exact head3220_29
theorem block3220_30_0_12 : part kit data 2 2 0 [5, 72, 144] (win p32_30 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_30 : [[5, 72, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_30) (n:=12) (by decide +kernel) block3220_30_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_30Unit : (win reps3 30 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 30 1 = [[5, 72, 144]] by decide +kernel]
  exact head3220_30
theorem block3220_31_0_9 : part kit data 2 2 0 [5, 96, 144] (win p32_31 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_31 : [[5, 96, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_31) (n:=9) (by decide +kernel) block3220_31_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_31Unit : (win reps3 31 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 31 1 = [[5, 96, 144]] by decide +kernel]
  exact head3220_31

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_32_0_8 : part kit data 2 2 0 [5, 96, 264] (win p32_32 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_32 : [[5, 96, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_32) (n:=8) (by decide +kernel) block3220_32_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_32Unit : (win reps3 32 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 32 1 = [[5, 96, 264]] by decide +kernel]
  exact head3220_32
theorem block3220_33_0_10 : part kit data 2 2 0 [5, 144, 264] (win p32_33 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_33 : [[5, 144, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_33) (n:=10) (by decide +kernel) block3220_33_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_33Unit : (win reps3 33 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 33 1 = [[5, 144, 264]] by decide +kernel]
  exact head3220_33
theorem block3220_34_0_9 : part kit data 2 2 0 [5, 192, 264] (win p32_34 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_34 : [[5, 192, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_34) (n:=9) (by decide +kernel) block3220_34_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_34Unit : (win reps3 34 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 34 1 = [[5, 192, 264]] by decide +kernel]
  exact head3220_34
theorem block3220_35_0_11 : part kit data 2 2 0 [6, 9, 96] (win p32_35 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_35 : [[6, 9, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_35) (n:=11) (by decide +kernel) block3220_35_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_35Unit : (win reps3 35 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 35 1 = [[6, 9, 96]] by decide +kernel]
  exact head3220_35
theorem block3220_36_0_8 : part kit data 2 2 0 [6, 9, 192] (win p32_36 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_36 : [[6, 9, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_36) (n:=8) (by decide +kernel) block3220_36_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_36Unit : (win reps3 36 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 36 1 = [[6, 9, 192]] by decide +kernel]
  exact head3220_36
theorem block3220_37_0_10 : part kit data 2 2 0 [6, 17, 72] (win p32_37 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_37 : [[6, 17, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_37) (n:=10) (by decide +kernel) block3220_37_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_37Unit : (win reps3 37 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 37 1 = [[6, 17, 72]] by decide +kernel]
  exact head3220_37
theorem block3220_38_0_11 : part kit data 2 2 0 [6, 17, 96] (win p32_38 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_38 : [[6, 17, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_38) (n:=11) (by decide +kernel) block3220_38_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_38Unit : (win reps3 38 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 38 1 = [[6, 17, 96]] by decide +kernel]
  exact head3220_38
theorem block3220_39_0_10 : part kit data 2 2 0 [6, 17, 192] (win p32_39 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_39 : [[6, 17, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_39) (n:=10) (by decide +kernel) block3220_39_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_39Unit : (win reps3 39 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 39 1 = [[6, 17, 192]] by decide +kernel]
  exact head3220_39

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_40_0_8 : part kit data 2 2 0 [6, 17, 264] (win p32_40 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_40 : [[6, 17, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_40) (n:=8) (by decide +kernel) block3220_40_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_40Unit : (win reps3 40 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 40 1 = [[6, 17, 264]] by decide +kernel]
  exact head3220_40
theorem block3220_41_0_9 : part kit data 2 2 0 [6, 24, 33] (win p32_41 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_41 : [[6, 24, 33]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_41) (n:=9) (by decide +kernel) block3220_41_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_41Unit : (win reps3 41 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 41 1 = [[6, 24, 33]] by decide +kernel]
  exact head3220_41
theorem block3220_42_0_10 : part kit data 2 2 0 [6, 24, 96] (win p32_42 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_42 : [[6, 24, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_42) (n:=10) (by decide +kernel) block3220_42_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_42Unit : (win reps3 42 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 42 1 = [[6, 24, 96]] by decide +kernel]
  exact head3220_42
theorem block3220_43_0_8 : part kit data 2 2 0 [6, 24, 129] (win p32_43 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_43 : [[6, 24, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_43) (n:=8) (by decide +kernel) block3220_43_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_43Unit : (win reps3 43 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 43 1 = [[6, 24, 129]] by decide +kernel]
  exact head3220_43
theorem block3220_44_0_10 : part kit data 2 2 0 [6, 24, 192] (win p32_44 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_44 : [[6, 24, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_44) (n:=10) (by decide +kernel) block3220_44_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_44Unit : (win reps3 44 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 44 1 = [[6, 24, 192]] by decide +kernel]
  exact head3220_44
theorem block3220_45_0_9 : part kit data 2 2 0 [6, 33, 72] (win p32_45 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_45 : [[6, 33, 72]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_45) (n:=9) (by decide +kernel) block3220_45_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_45Unit : (win reps3 45 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 45 1 = [[6, 33, 72]] by decide +kernel]
  exact head3220_45
theorem block3220_46_0_8 : part kit data 2 2 0 [6, 33, 144] (win p32_46 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_46 : [[6, 33, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_46) (n:=8) (by decide +kernel) block3220_46_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_46Unit : (win reps3 46 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 46 1 = [[6, 33, 144]] by decide +kernel]
  exact head3220_46
theorem block3220_47_0_8 : part kit data 2 2 0 [6, 33, 192] (win p32_47 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_47 : [[6, 33, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_47) (n:=8) (by decide +kernel) block3220_47_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_47Unit : (win reps3 47 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 47 1 = [[6, 33, 192]] by decide +kernel]
  exact head3220_47

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_48_0_11 : part kit data 2 2 0 [6, 33, 264] (win p32_48 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_48 : [[6, 33, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_48) (n:=11) (by decide +kernel) block3220_48_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_48Unit : (win reps3 48 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 48 1 = [[6, 33, 264]] by decide +kernel]
  exact head3220_48
theorem block3220_49_0_16 : part kit data 2 2 0 [6, 72, 129] (win p32_49 0 16) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_49 : [[6, 72, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_49) (n:=16) (by decide +kernel) block3220_49_0_16) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_49Unit : (win reps3 49 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 49 1 = [[6, 72, 129]] by decide +kernel]
  exact head3220_49
theorem block3220_50_0_9 : part kit data 2 2 0 [6, 72, 144] (win p32_50 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_50 : [[6, 72, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_50) (n:=9) (by decide +kernel) block3220_50_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_50Unit : (win reps3 50 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 50 1 = [[6, 72, 144]] by decide +kernel]
  exact head3220_50
theorem block3220_51_0_11 : part kit data 2 2 0 [6, 96, 129] (win p32_51 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_51 : [[6, 96, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_51) (n:=11) (by decide +kernel) block3220_51_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_51Unit : (win reps3 51 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 51 1 = [[6, 96, 129]] by decide +kernel]
  exact head3220_51
theorem block3220_52_0_10 : part kit data 2 2 0 [6, 96, 144] (win p32_52 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_52 : [[6, 96, 144]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_52) (n:=10) (by decide +kernel) block3220_52_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_52Unit : (win reps3 52 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 52 1 = [[6, 96, 144]] by decide +kernel]
  exact head3220_52
theorem block3220_53_0_11 : part kit data 2 2 0 [6, 96, 264] (win p32_53 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_53 : [[6, 96, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_53) (n:=11) (by decide +kernel) block3220_53_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_53Unit : (win reps3 53 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 53 1 = [[6, 96, 264]] by decide +kernel]
  exact head3220_53
theorem block3220_54_0_8 : part kit data 2 2 0 [6, 129, 264] (win p32_54 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_54 : [[6, 129, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_54) (n:=8) (by decide +kernel) block3220_54_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_54Unit : (win reps3 54 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 54 1 = [[6, 129, 264]] by decide +kernel]
  exact head3220_54
theorem block3220_55_0_9 : part kit data 2 2 0 [6, 144, 264] (win p32_55 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_55 : [[6, 144, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_55) (n:=9) (by decide +kernel) block3220_55_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_55Unit : (win reps3 55 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 55 1 = [[6, 144, 264]] by decide +kernel]
  exact head3220_55

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3220_56_0_7 : part kit data 2 2 0 [6, 192, 264] (win p32_56 0 7) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_56 : [[6, 192, 264]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_56) (n:=7) (by decide +kernel) block3220_56_0_7) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_56Unit : (win reps3 56 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 56 1 = [[6, 192, 264]] by decide +kernel]
  exact head3220_56
theorem block3220_57_0_14 : part kit data 2 2 0 [12, 17, 34] (win p32_57 0 14) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_57 : [[12, 17, 34]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_57) (n:=14) (by decide +kernel) block3220_57_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_57Unit : (win reps3 57 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 57 1 = [[12, 17, 34]] by decide +kernel]
  exact head3220_57
theorem block3220_58_0_9 : part kit data 2 2 0 [12, 17, 66] (win p32_58 0 9) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_58 : [[12, 17, 66]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_58) (n:=9) (by decide +kernel) block3220_58_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_58Unit : (win reps3 58 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 58 1 = [[12, 17, 66]] by decide +kernel]
  exact head3220_58
theorem block3220_59_0_10 : part kit data 2 2 0 [12, 17, 96] (win p32_59 0 10) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_59 : [[12, 17, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_59) (n:=10) (by decide +kernel) block3220_59_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_59Unit : (win reps3 59 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 59 1 = [[12, 17, 96]] by decide +kernel]
  exact head3220_59
theorem block3220_60_0_12 : part kit data 2 2 0 [12, 17, 192] (win p32_60 0 12) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_60 : [[12, 17, 192]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_60) (n:=12) (by decide +kernel) block3220_60_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_60Unit : (win reps3 60 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 60 1 = [[12, 17, 192]] by decide +kernel]
  exact head3220_60
theorem block3220_61_0_13 : part kit data 2 2 0 [12, 18, 33] (win p32_61 0 13) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_61 : [[12, 18, 33]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_61) (n:=13) (by decide +kernel) block3220_61_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_61Unit : (win reps3 61 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 61 1 = [[12, 18, 33]] by decide +kernel]
  exact head3220_61
theorem block3220_62_0_8 : part kit data 2 2 0 [12, 18, 96] (win p32_62 0 8) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_62 : [[12, 18, 96]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_62) (n:=8) (by decide +kernel) block3220_62_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_62Unit : (win reps3 62 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 62 1 = [[12, 18, 96]] by decide +kernel]
  exact head3220_62
theorem block3220_63_0_11 : part kit data 2 2 0 [12, 18, 129] (win p32_63 0 11) 42535295865117307932921825928971026431 = true := 
  quick_part3 qset qplek qlen2 qlen2 qlen0 qtab2 qtab2 qtab0 (by decide +kernel)
theorem head3220_63 : [[12, 18, 129]].all (rowCheck kit data bundle 3 2 2 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p32_63) (n:=11) (by decide +kernel) block3220_63_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head3220_63Unit : (win reps3 63 1).all (rowCheck kit data bundle 3 2 2 0) = true := by
  rw [show win reps3 63 1 = [[12, 18, 129]] by decide +kernel]
  exact head3220_63

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY8
