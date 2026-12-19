module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY0G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_234_244 : Memo.valid (kit.bits 2) 234 (win data2 234 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_244_252 : Memo.valid (kit.bits 2) 244 (win data2 244 8) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_252_259 : Memo.valid (kit.bits 2) 252 (win data2 252 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_259_266 : Memo.valid (kit.bits 2) 259 (win data2 259 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_266_273 : Memo.valid (kit.bits 2) 266 (win data2 266 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_273_281 : Memo.valid (kit.bits 2) 273 (win data2 273 8) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_281_290 : Memo.valid (kit.bits 2) 281 (win data2 281 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_290_299 : Memo.valid (kit.bits 2) 290 (win data2 290 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_299_328 : Memo.valid (kit.bits 2) 299 (win data2 299 29) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_328_375 : Memo.valid (kit.bits 2) 328 (win data2 328 47) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_375_460 : Memo.valid (kit.bits 2) 375 (win data2 375 85) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_460_474 : Memo.valid (kit.bits 2) 460 (win data2 460 14) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_474_483 : Memo.valid (kit.bits 2) 474 (win data2 474 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_483_490 : Memo.valid (kit.bits 2) 483 (win data2 483 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_490_498 : Memo.valid (kit.bits 2) 490 (win data2 490 8) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_498_542 : Memo.valid (kit.bits 2) 498 (win data2 498 44) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_542_549 : Memo.valid (kit.bits 2) 542 (win data2 542 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_549_556 : Memo.valid (kit.bits 2) 549 (win data2 549 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_556_563 : Memo.valid (kit.bits 2) 556 (win data2 556 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_563_570 : Memo.valid (kit.bits 2) 563 (win data2 563 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_570_580 : Memo.valid (kit.bits 2) 570 (win data2 570 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_580_604 : Memo.valid (kit.bits 2) 580 (win data2 580 24) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_604_617 : Memo.valid (kit.bits 2) 604 (win data2 604 13) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_617_624 : Memo.valid (kit.bits 2) 617 (win data2 617 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 624 := by decide +kernel
theorem fact2Join_7_21 : Memo.valid (kit.bits 2) 7 (win data2 7 14) = true :=
  splitFact (i:=7) (n:=7) (m:=7) fact2_7_14 fact2_14_21 (by rw [fact2Length]; decide)
theorem fact2Join_0_21 : Memo.valid (kit.bits 2) 0 (win data2 0 21) = true :=
  splitFact (i:=0) (n:=7) (m:=14) fact2_0_7 fact2Join_7_21 (by rw [fact2Length]; decide)
theorem fact2Join_21_35 : Memo.valid (kit.bits 2) 21 (win data2 21 14) = true :=
  splitFact (i:=21) (n:=7) (m:=7) fact2_21_28 fact2_28_35 (by rw [fact2Length]; decide)
theorem fact2Join_35_49 : Memo.valid (kit.bits 2) 35 (win data2 35 14) = true :=
  splitFact (i:=35) (n:=7) (m:=7) fact2_35_42 fact2_42_49 (by rw [fact2Length]; decide)
theorem fact2Join_21_49 : Memo.valid (kit.bits 2) 21 (win data2 21 28) = true :=
  splitFact (i:=21) (n:=14) (m:=14) fact2Join_21_35 fact2Join_35_49 (by rw [fact2Length]; decide)
theorem fact2Join_0_49 : Memo.valid (kit.bits 2) 0 (win data2 0 49) = true :=
  splitFact (i:=0) (n:=21) (m:=28) fact2Join_0_21 fact2Join_21_49 (by rw [fact2Length]; decide)
theorem fact2Join_56_70 : Memo.valid (kit.bits 2) 56 (win data2 56 14) = true :=
  splitFact (i:=56) (n:=7) (m:=7) fact2_56_63 fact2_63_70 (by rw [fact2Length]; decide)
theorem fact2Join_49_70 : Memo.valid (kit.bits 2) 49 (win data2 49 21) = true :=
  splitFact (i:=49) (n:=7) (m:=14) fact2_49_56 fact2Join_56_70 (by rw [fact2Length]; decide)
theorem fact2Join_70_84 : Memo.valid (kit.bits 2) 70 (win data2 70 14) = true :=
  splitFact (i:=70) (n:=7) (m:=7) fact2_70_77 fact2_77_84 (by rw [fact2Length]; decide)
theorem fact2Join_84_98 : Memo.valid (kit.bits 2) 84 (win data2 84 14) = true :=
  splitFact (i:=84) (n:=7) (m:=7) fact2_84_91 fact2_91_98 (by rw [fact2Length]; decide)
theorem fact2Join_70_98 : Memo.valid (kit.bits 2) 70 (win data2 70 28) = true :=
  splitFact (i:=70) (n:=14) (m:=14) fact2Join_70_84 fact2Join_84_98 (by rw [fact2Length]; decide)
theorem fact2Join_49_98 : Memo.valid (kit.bits 2) 49 (win data2 49 49) = true :=
  splitFact (i:=49) (n:=21) (m:=28) fact2Join_49_70 fact2Join_70_98 (by rw [fact2Length]; decide)
theorem fact2Join_0_98 : Memo.valid (kit.bits 2) 0 (win data2 0 98) = true :=
  splitFact (i:=0) (n:=49) (m:=49) fact2Join_0_49 fact2Join_49_98 (by rw [fact2Length]; decide)
theorem fact2Join_105_119 : Memo.valid (kit.bits 2) 105 (win data2 105 14) = true :=
  splitFact (i:=105) (n:=7) (m:=7) fact2_105_112 fact2_112_119 (by rw [fact2Length]; decide)
theorem fact2Join_98_119 : Memo.valid (kit.bits 2) 98 (win data2 98 21) = true :=
  splitFact (i:=98) (n:=7) (m:=14) fact2_98_105 fact2Join_105_119 (by rw [fact2Length]; decide)
theorem fact2Join_119_135 : Memo.valid (kit.bits 2) 119 (win data2 119 16) = true :=
  splitFact (i:=119) (n:=8) (m:=8) fact2_119_127 fact2_127_135 (by rw [fact2Length]; decide)
theorem fact2Join_135_149 : Memo.valid (kit.bits 2) 135 (win data2 135 14) = true :=
  splitFact (i:=135) (n:=7) (m:=7) fact2_135_142 fact2_142_149 (by rw [fact2Length]; decide)
theorem fact2Join_119_149 : Memo.valid (kit.bits 2) 119 (win data2 119 30) = true :=
  splitFact (i:=119) (n:=16) (m:=14) fact2Join_119_135 fact2Join_135_149 (by rw [fact2Length]; decide)
theorem fact2Join_98_149 : Memo.valid (kit.bits 2) 98 (win data2 98 51) = true :=
  splitFact (i:=98) (n:=21) (m:=30) fact2Join_98_119 fact2Join_119_149 (by rw [fact2Length]; decide)
theorem fact2Join_156_171 : Memo.valid (kit.bits 2) 156 (win data2 156 15) = true :=
  splitFact (i:=156) (n:=7) (m:=8) fact2_156_163 fact2_163_171 (by rw [fact2Length]; decide)
theorem fact2Join_149_171 : Memo.valid (kit.bits 2) 149 (win data2 149 22) = true :=
  splitFact (i:=149) (n:=7) (m:=15) fact2_149_156 fact2Join_156_171 (by rw [fact2Length]; decide)
theorem fact2Join_171_186 : Memo.valid (kit.bits 2) 171 (win data2 171 15) = true :=
  splitFact (i:=171) (n:=8) (m:=7) fact2_171_179 fact2_179_186 (by rw [fact2Length]; decide)
theorem fact2Join_186_200 : Memo.valid (kit.bits 2) 186 (win data2 186 14) = true :=
  splitFact (i:=186) (n:=7) (m:=7) fact2_186_193 fact2_193_200 (by rw [fact2Length]; decide)
theorem fact2Join_171_200 : Memo.valid (kit.bits 2) 171 (win data2 171 29) = true :=
  splitFact (i:=171) (n:=15) (m:=14) fact2Join_171_186 fact2Join_186_200 (by rw [fact2Length]; decide)
theorem fact2Join_149_200 : Memo.valid (kit.bits 2) 149 (win data2 149 51) = true :=
  splitFact (i:=149) (n:=22) (m:=29) fact2Join_149_171 fact2Join_171_200 (by rw [fact2Length]; decide)
theorem fact2Join_98_200 : Memo.valid (kit.bits 2) 98 (win data2 98 102) = true :=
  splitFact (i:=98) (n:=51) (m:=51) fact2Join_98_149 fact2Join_149_200 (by rw [fact2Length]; decide)
theorem fact2Join_0_200 : Memo.valid (kit.bits 2) 0 (win data2 0 200) = true :=
  splitFact (i:=0) (n:=98) (m:=102) fact2Join_0_98 fact2Join_98_200 (by rw [fact2Length]; decide)
theorem fact2Join_207_225 : Memo.valid (kit.bits 2) 207 (win data2 207 18) = true :=
  splitFact (i:=207) (n:=7) (m:=11) fact2_207_214 fact2_214_225 (by rw [fact2Length]; decide)
theorem fact2Join_200_225 : Memo.valid (kit.bits 2) 200 (win data2 200 25) = true :=
  splitFact (i:=200) (n:=7) (m:=18) fact2_200_207 fact2Join_207_225 (by rw [fact2Length]; decide)
theorem fact2Join_225_244 : Memo.valid (kit.bits 2) 225 (win data2 225 19) = true :=
  splitFact (i:=225) (n:=9) (m:=10) fact2_225_234 fact2_234_244 (by rw [fact2Length]; decide)
theorem fact2Join_244_259 : Memo.valid (kit.bits 2) 244 (win data2 244 15) = true :=
  splitFact (i:=244) (n:=8) (m:=7) fact2_244_252 fact2_252_259 (by rw [fact2Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Join_225_259 : Memo.valid (kit.bits 2) 225 (win data2 225 34) = true :=
  splitFact (i:=225) (n:=19) (m:=15) fact2Join_225_244 fact2Join_244_259 (by rw [fact2Length]; decide)
theorem fact2Join_200_259 : Memo.valid (kit.bits 2) 200 (win data2 200 59) = true :=
  splitFact (i:=200) (n:=25) (m:=34) fact2Join_200_225 fact2Join_225_259 (by rw [fact2Length]; decide)
theorem fact2Join_266_281 : Memo.valid (kit.bits 2) 266 (win data2 266 15) = true :=
  splitFact (i:=266) (n:=7) (m:=8) fact2_266_273 fact2_273_281 (by rw [fact2Length]; decide)
theorem fact2Join_259_281 : Memo.valid (kit.bits 2) 259 (win data2 259 22) = true :=
  splitFact (i:=259) (n:=7) (m:=15) fact2_259_266 fact2Join_266_281 (by rw [fact2Length]; decide)
theorem fact2Join_281_299 : Memo.valid (kit.bits 2) 281 (win data2 281 18) = true :=
  splitFact (i:=281) (n:=9) (m:=9) fact2_281_290 fact2_290_299 (by rw [fact2Length]; decide)
theorem fact2Join_299_375 : Memo.valid (kit.bits 2) 299 (win data2 299 76) = true :=
  splitFact (i:=299) (n:=29) (m:=47) fact2_299_328 fact2_328_375 (by rw [fact2Length]; decide)
theorem fact2Join_281_375 : Memo.valid (kit.bits 2) 281 (win data2 281 94) = true :=
  splitFact (i:=281) (n:=18) (m:=76) fact2Join_281_299 fact2Join_299_375 (by rw [fact2Length]; decide)
theorem fact2Join_259_375 : Memo.valid (kit.bits 2) 259 (win data2 259 116) = true :=
  splitFact (i:=259) (n:=22) (m:=94) fact2Join_259_281 fact2Join_281_375 (by rw [fact2Length]; decide)
theorem fact2Join_200_375 : Memo.valid (kit.bits 2) 200 (win data2 200 175) = true :=
  splitFact (i:=200) (n:=59) (m:=116) fact2Join_200_259 fact2Join_259_375 (by rw [fact2Length]; decide)
theorem fact2Join_460_483 : Memo.valid (kit.bits 2) 460 (win data2 460 23) = true :=
  splitFact (i:=460) (n:=14) (m:=9) fact2_460_474 fact2_474_483 (by rw [fact2Length]; decide)
theorem fact2Join_375_483 : Memo.valid (kit.bits 2) 375 (win data2 375 108) = true :=
  splitFact (i:=375) (n:=85) (m:=23) fact2_375_460 fact2Join_460_483 (by rw [fact2Length]; decide)
theorem fact2Join_483_498 : Memo.valid (kit.bits 2) 483 (win data2 483 15) = true :=
  splitFact (i:=483) (n:=7) (m:=8) fact2_483_490 fact2_490_498 (by rw [fact2Length]; decide)
theorem fact2Join_498_549 : Memo.valid (kit.bits 2) 498 (win data2 498 51) = true :=
  splitFact (i:=498) (n:=44) (m:=7) fact2_498_542 fact2_542_549 (by rw [fact2Length]; decide)
theorem fact2Join_483_549 : Memo.valid (kit.bits 2) 483 (win data2 483 66) = true :=
  splitFact (i:=483) (n:=15) (m:=51) fact2Join_483_498 fact2Join_498_549 (by rw [fact2Length]; decide)
theorem fact2Join_375_549 : Memo.valid (kit.bits 2) 375 (win data2 375 174) = true :=
  splitFact (i:=375) (n:=108) (m:=66) fact2Join_375_483 fact2Join_483_549 (by rw [fact2Length]; decide)
theorem fact2Join_556_570 : Memo.valid (kit.bits 2) 556 (win data2 556 14) = true :=
  splitFact (i:=556) (n:=7) (m:=7) fact2_556_563 fact2_563_570 (by rw [fact2Length]; decide)
theorem fact2Join_549_570 : Memo.valid (kit.bits 2) 549 (win data2 549 21) = true :=
  splitFact (i:=549) (n:=7) (m:=14) fact2_549_556 fact2Join_556_570 (by rw [fact2Length]; decide)
theorem fact2Join_570_604 : Memo.valid (kit.bits 2) 570 (win data2 570 34) = true :=
  splitFact (i:=570) (n:=10) (m:=24) fact2_570_580 fact2_580_604 (by rw [fact2Length]; decide)
theorem fact2Join_604_624 : Memo.valid (kit.bits 2) 604 (win data2 604 20) = true :=
  splitFact (i:=604) (n:=13) (m:=7) fact2_604_617 fact2_617_624 (by rw [fact2Length]; decide)
theorem fact2Join_570_624 : Memo.valid (kit.bits 2) 570 (win data2 570 54) = true :=
  splitFact (i:=570) (n:=34) (m:=20) fact2Join_570_604 fact2Join_604_624 (by rw [fact2Length]; decide)
theorem fact2Join_549_624 : Memo.valid (kit.bits 2) 549 (win data2 549 75) = true :=
  splitFact (i:=549) (n:=21) (m:=54) fact2Join_549_570 fact2Join_570_624 (by rw [fact2Length]; decide)
theorem fact2Join_375_624 : Memo.valid (kit.bits 2) 375 (win data2 375 249) = true :=
  splitFact (i:=375) (n:=174) (m:=75) fact2Join_375_549 fact2Join_549_624 (by rw [fact2Length]; decide)
theorem fact2Join_200_624 : Memo.valid (kit.bits 2) 200 (win data2 200 424) = true :=
  splitFact (i:=200) (n:=175) (m:=249) fact2Join_200_375 fact2Join_375_624 (by rw [fact2Length]; decide)
theorem fact2Join_0_624 : Memo.valid (kit.bits 2) 0 (win data2 0 624) = true :=
  splitFact (i:=0) (n:=200) (m:=424) fact2Join_0_200 fact2Join_200_624 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_624

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_3 : Memo.valid (kit.bits 3) 0 (win data3 0 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_3_6 : Memo.valid (kit.bits 3) 3 (win data3 3 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_6_10 : Memo.valid (kit.bits 3) 6 (win data3 6 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_10_13 : Memo.valid (kit.bits 3) 10 (win data3 10 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_13_17 : Memo.valid (kit.bits 3) 13 (win data3 13 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_17_22 : Memo.valid (kit.bits 3) 17 (win data3 17 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_22_26 : Memo.valid (kit.bits 3) 22 (win data3 22 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_26_29 : Memo.valid (kit.bits 3) 26 (win data3 26 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_29_33 : Memo.valid (kit.bits 3) 29 (win data3 29 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_33_37 : Memo.valid (kit.bits 3) 33 (win data3 33 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_37_40 : Memo.valid (kit.bits 3) 37 (win data3 37 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_40_43 : Memo.valid (kit.bits 3) 40 (win data3 40 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_43_46 : Memo.valid (kit.bits 3) 43 (win data3 43 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_46_49 : Memo.valid (kit.bits 3) 46 (win data3 46 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_49_52 : Memo.valid (kit.bits 3) 49 (win data3 49 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_52_55 : Memo.valid (kit.bits 3) 52 (win data3 52 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_55_58 : Memo.valid (kit.bits 3) 55 (win data3 55 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_58_61 : Memo.valid (kit.bits 3) 58 (win data3 58 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_61_64 : Memo.valid (kit.bits 3) 61 (win data3 61 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_64_67 : Memo.valid (kit.bits 3) 64 (win data3 64 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_67_70 : Memo.valid (kit.bits 3) 67 (win data3 67 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_70_74 : Memo.valid (kit.bits 3) 70 (win data3 70 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_74_77 : Memo.valid (kit.bits 3) 74 (win data3 74 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_77_80 : Memo.valid (kit.bits 3) 77 (win data3 77 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_80_83 : Memo.valid (kit.bits 3) 80 (win data3 80 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_83_86 : Memo.valid (kit.bits 3) 83 (win data3 83 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_86_89 : Memo.valid (kit.bits 3) 86 (win data3 86 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_89_92 : Memo.valid (kit.bits 3) 89 (win data3 89 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_92_95 : Memo.valid (kit.bits 3) 92 (win data3 92 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_95_98 : Memo.valid (kit.bits 3) 95 (win data3 95 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_98_101 : Memo.valid (kit.bits 3) 98 (win data3 98 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_101_105 : Memo.valid (kit.bits 3) 101 (win data3 101 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_105_108 : Memo.valid (kit.bits 3) 105 (win data3 105 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_108_112 : Memo.valid (kit.bits 3) 108 (win data3 108 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_112_116 : Memo.valid (kit.bits 3) 112 (win data3 112 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_116_120 : Memo.valid (kit.bits 3) 116 (win data3 116 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_120_124 : Memo.valid (kit.bits 3) 120 (win data3 120 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_124_135 : Memo.valid (kit.bits 3) 124 (win data3 124 11) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_135_141 : Memo.valid (kit.bits 3) 135 (win data3 135 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_141_145 : Memo.valid (kit.bits 3) 141 (win data3 141 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_145_150 : Memo.valid (kit.bits 3) 145 (win data3 145 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_150_154 : Memo.valid (kit.bits 3) 150 (win data3 150 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_154_157 : Memo.valid (kit.bits 3) 154 (win data3 154 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_157_162 : Memo.valid (kit.bits 3) 157 (win data3 157 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_162_165 : Memo.valid (kit.bits 3) 162 (win data3 162 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_165_171 : Memo.valid (kit.bits 3) 165 (win data3 165 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_171_179 : Memo.valid (kit.bits 3) 171 (win data3 171 8) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_179_182 : Memo.valid (kit.bits 3) 179 (win data3 179 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_182_185 : Memo.valid (kit.bits 3) 182 (win data3 182 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_185_188 : Memo.valid (kit.bits 3) 185 (win data3 185 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_188_191 : Memo.valid (kit.bits 3) 188 (win data3 188 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_191_194 : Memo.valid (kit.bits 3) 191 (win data3 191 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_194_197 : Memo.valid (kit.bits 3) 194 (win data3 194 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_197_200 : Memo.valid (kit.bits 3) 197 (win data3 197 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_200_203 : Memo.valid (kit.bits 3) 200 (win data3 200 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_203_206 : Memo.valid (kit.bits 3) 203 (win data3 203 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_206_209 : Memo.valid (kit.bits 3) 206 (win data3 206 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_209_212 : Memo.valid (kit.bits 3) 209 (win data3 209 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_212_217 : Memo.valid (kit.bits 3) 212 (win data3 212 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_217_220 : Memo.valid (kit.bits 3) 217 (win data3 217 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_220_223 : Memo.valid (kit.bits 3) 220 (win data3 220 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_223_226 : Memo.valid (kit.bits 3) 223 (win data3 223 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_226_230 : Memo.valid (kit.bits 3) 226 (win data3 226 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_230_236 : Memo.valid (kit.bits 3) 230 (win data3 230 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_236_242 : Memo.valid (kit.bits 3) 236 (win data3 236 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_242_247 : Memo.valid (kit.bits 3) 242 (win data3 242 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_247_252 : Memo.valid (kit.bits 3) 247 (win data3 247 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_252_256 : Memo.valid (kit.bits 3) 252 (win data3 252 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_256_259 : Memo.valid (kit.bits 3) 256 (win data3 256 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_259_262 : Memo.valid (kit.bits 3) 259 (win data3 259 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_262_266 : Memo.valid (kit.bits 3) 262 (win data3 262 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_266_269 : Memo.valid (kit.bits 3) 266 (win data3 266 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_269_275 : Memo.valid (kit.bits 3) 269 (win data3 269 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_275_278 : Memo.valid (kit.bits 3) 275 (win data3 275 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_278_281 : Memo.valid (kit.bits 3) 278 (win data3 278 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_281_285 : Memo.valid (kit.bits 3) 281 (win data3 281 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_285_289 : Memo.valid (kit.bits 3) 285 (win data3 285 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_289_294 : Memo.valid (kit.bits 3) 289 (win data3 289 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_294_300 : Memo.valid (kit.bits 3) 294 (win data3 294 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_300_306 : Memo.valid (kit.bits 3) 300 (win data3 300 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_306_316 : Memo.valid (kit.bits 3) 306 (win data3 306 10) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_316_323 : Memo.valid (kit.bits 3) 316 (win data3 316 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_323_334 : Memo.valid (kit.bits 3) 323 (win data3 323 11) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_334_343 : Memo.valid (kit.bits 3) 334 (win data3 334 9) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_343_353 : Memo.valid (kit.bits 3) 343 (win data3 343 10) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_353_400 : Memo.valid (kit.bits 3) 353 (win data3 353 47) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_400_425 : Memo.valid (kit.bits 3) 400 (win data3 400 25) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_425_445 : Memo.valid (kit.bits 3) 425 (win data3 425 20) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_445_474 : Memo.valid (kit.bits 3) 445 (win data3 445 29) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_474_544 : Memo.valid (kit.bits 3) 474 (win data3 474 70) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_544_569 : Memo.valid (kit.bits 3) 544 (win data3 544 25) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_569_592 : Memo.valid (kit.bits 3) 569 (win data3 569 23) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_592_636 : Memo.valid (kit.bits 3) 592 (win data3 592 44) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_636_643 : Memo.valid (kit.bits 3) 636 (win data3 636 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 643 := by decide +kernel
theorem fact3Join_0_6 : Memo.valid (kit.bits 3) 0 (win data3 0 6) = true :=
  splitFact (i:=0) (n:=3) (m:=3) fact3_0_3 fact3_3_6 (by rw [fact3Length]; decide)
theorem fact3Join_10_17 : Memo.valid (kit.bits 3) 10 (win data3 10 7) = true :=
  splitFact (i:=10) (n:=3) (m:=4) fact3_10_13 fact3_13_17 (by rw [fact3Length]; decide)
theorem fact3Join_6_17 : Memo.valid (kit.bits 3) 6 (win data3 6 11) = true :=
  splitFact (i:=6) (n:=4) (m:=7) fact3_6_10 fact3Join_10_17 (by rw [fact3Length]; decide)
theorem fact3Join_0_17 : Memo.valid (kit.bits 3) 0 (win data3 0 17) = true :=
  splitFact (i:=0) (n:=6) (m:=11) fact3Join_0_6 fact3Join_6_17 (by rw [fact3Length]; decide)
theorem fact3Join_22_29 : Memo.valid (kit.bits 3) 22 (win data3 22 7) = true :=
  splitFact (i:=22) (n:=4) (m:=3) fact3_22_26 fact3_26_29 (by rw [fact3Length]; decide)
theorem fact3Join_17_29 : Memo.valid (kit.bits 3) 17 (win data3 17 12) = true :=
  splitFact (i:=17) (n:=5) (m:=7) fact3_17_22 fact3Join_22_29 (by rw [fact3Length]; decide)
theorem fact3Join_33_40 : Memo.valid (kit.bits 3) 33 (win data3 33 7) = true :=
  splitFact (i:=33) (n:=4) (m:=3) fact3_33_37 fact3_37_40 (by rw [fact3Length]; decide)
theorem fact3Join_29_40 : Memo.valid (kit.bits 3) 29 (win data3 29 11) = true :=
  splitFact (i:=29) (n:=4) (m:=7) fact3_29_33 fact3Join_33_40 (by rw [fact3Length]; decide)
theorem fact3Join_17_40 : Memo.valid (kit.bits 3) 17 (win data3 17 23) = true :=
  splitFact (i:=17) (n:=12) (m:=11) fact3Join_17_29 fact3Join_29_40 (by rw [fact3Length]; decide)
theorem fact3Join_0_40 : Memo.valid (kit.bits 3) 0 (win data3 0 40) = true :=
  splitFact (i:=0) (n:=17) (m:=23) fact3Join_0_17 fact3Join_17_40 (by rw [fact3Length]; decide)
theorem fact3Join_43_49 : Memo.valid (kit.bits 3) 43 (win data3 43 6) = true :=
  splitFact (i:=43) (n:=3) (m:=3) fact3_43_46 fact3_46_49 (by rw [fact3Length]; decide)
theorem fact3Join_40_49 : Memo.valid (kit.bits 3) 40 (win data3 40 9) = true :=
  splitFact (i:=40) (n:=3) (m:=6) fact3_40_43 fact3Join_43_49 (by rw [fact3Length]; decide)
theorem fact3Join_52_58 : Memo.valid (kit.bits 3) 52 (win data3 52 6) = true :=
  splitFact (i:=52) (n:=3) (m:=3) fact3_52_55 fact3_55_58 (by rw [fact3Length]; decide)
theorem fact3Join_49_58 : Memo.valid (kit.bits 3) 49 (win data3 49 9) = true :=
  splitFact (i:=49) (n:=3) (m:=6) fact3_49_52 fact3Join_52_58 (by rw [fact3Length]; decide)
theorem fact3Join_40_58 : Memo.valid (kit.bits 3) 40 (win data3 40 18) = true :=
  splitFact (i:=40) (n:=9) (m:=9) fact3Join_40_49 fact3Join_49_58 (by rw [fact3Length]; decide)
theorem fact3Join_61_67 : Memo.valid (kit.bits 3) 61 (win data3 61 6) = true :=
  splitFact (i:=61) (n:=3) (m:=3) fact3_61_64 fact3_64_67 (by rw [fact3Length]; decide)
theorem fact3Join_58_67 : Memo.valid (kit.bits 3) 58 (win data3 58 9) = true :=
  splitFact (i:=58) (n:=3) (m:=6) fact3_58_61 fact3Join_61_67 (by rw [fact3Length]; decide)
theorem fact3Join_70_77 : Memo.valid (kit.bits 3) 70 (win data3 70 7) = true :=
  splitFact (i:=70) (n:=4) (m:=3) fact3_70_74 fact3_74_77 (by rw [fact3Length]; decide)
theorem fact3Join_67_77 : Memo.valid (kit.bits 3) 67 (win data3 67 10) = true :=
  splitFact (i:=67) (n:=3) (m:=7) fact3_67_70 fact3Join_70_77 (by rw [fact3Length]; decide)
theorem fact3Join_58_77 : Memo.valid (kit.bits 3) 58 (win data3 58 19) = true :=
  splitFact (i:=58) (n:=9) (m:=10) fact3Join_58_67 fact3Join_67_77 (by rw [fact3Length]; decide)
theorem fact3Join_40_77 : Memo.valid (kit.bits 3) 40 (win data3 40 37) = true :=
  splitFact (i:=40) (n:=18) (m:=19) fact3Join_40_58 fact3Join_58_77 (by rw [fact3Length]; decide)
theorem fact3Join_0_77 : Memo.valid (kit.bits 3) 0 (win data3 0 77) = true :=
  splitFact (i:=0) (n:=40) (m:=37) fact3Join_0_40 fact3Join_40_77 (by rw [fact3Length]; decide)
theorem fact3Join_80_86 : Memo.valid (kit.bits 3) 80 (win data3 80 6) = true :=
  splitFact (i:=80) (n:=3) (m:=3) fact3_80_83 fact3_83_86 (by rw [fact3Length]; decide)
theorem fact3Join_77_86 : Memo.valid (kit.bits 3) 77 (win data3 77 9) = true :=
  splitFact (i:=77) (n:=3) (m:=6) fact3_77_80 fact3Join_80_86 (by rw [fact3Length]; decide)
theorem fact3Join_89_95 : Memo.valid (kit.bits 3) 89 (win data3 89 6) = true :=
  splitFact (i:=89) (n:=3) (m:=3) fact3_89_92 fact3_92_95 (by rw [fact3Length]; decide)
theorem fact3Join_86_95 : Memo.valid (kit.bits 3) 86 (win data3 86 9) = true :=
  splitFact (i:=86) (n:=3) (m:=6) fact3_86_89 fact3Join_89_95 (by rw [fact3Length]; decide)
theorem fact3Join_77_95 : Memo.valid (kit.bits 3) 77 (win data3 77 18) = true :=
  splitFact (i:=77) (n:=9) (m:=9) fact3Join_77_86 fact3Join_86_95 (by rw [fact3Length]; decide)
theorem fact3Join_98_105 : Memo.valid (kit.bits 3) 98 (win data3 98 7) = true :=
  splitFact (i:=98) (n:=3) (m:=4) fact3_98_101 fact3_101_105 (by rw [fact3Length]; decide)
theorem fact3Join_95_105 : Memo.valid (kit.bits 3) 95 (win data3 95 10) = true :=
  splitFact (i:=95) (n:=3) (m:=7) fact3_95_98 fact3Join_98_105 (by rw [fact3Length]; decide)
theorem fact3Join_108_116 : Memo.valid (kit.bits 3) 108 (win data3 108 8) = true :=
  splitFact (i:=108) (n:=4) (m:=4) fact3_108_112 fact3_112_116 (by rw [fact3Length]; decide)
theorem fact3Join_105_116 : Memo.valid (kit.bits 3) 105 (win data3 105 11) = true :=
  splitFact (i:=105) (n:=3) (m:=8) fact3_105_108 fact3Join_108_116 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_95_116 : Memo.valid (kit.bits 3) 95 (win data3 95 21) = true :=
  splitFact (i:=95) (n:=10) (m:=11) fact3Join_95_105 fact3Join_105_116 (by rw [fact3Length]; decide)
theorem fact3Join_77_116 : Memo.valid (kit.bits 3) 77 (win data3 77 39) = true :=
  splitFact (i:=77) (n:=18) (m:=21) fact3Join_77_95 fact3Join_95_116 (by rw [fact3Length]; decide)
theorem fact3Join_120_135 : Memo.valid (kit.bits 3) 120 (win data3 120 15) = true :=
  splitFact (i:=120) (n:=4) (m:=11) fact3_120_124 fact3_124_135 (by rw [fact3Length]; decide)
theorem fact3Join_116_135 : Memo.valid (kit.bits 3) 116 (win data3 116 19) = true :=
  splitFact (i:=116) (n:=4) (m:=15) fact3_116_120 fact3Join_120_135 (by rw [fact3Length]; decide)
theorem fact3Join_141_150 : Memo.valid (kit.bits 3) 141 (win data3 141 9) = true :=
  splitFact (i:=141) (n:=4) (m:=5) fact3_141_145 fact3_145_150 (by rw [fact3Length]; decide)
theorem fact3Join_135_150 : Memo.valid (kit.bits 3) 135 (win data3 135 15) = true :=
  splitFact (i:=135) (n:=6) (m:=9) fact3_135_141 fact3Join_141_150 (by rw [fact3Length]; decide)
theorem fact3Join_116_150 : Memo.valid (kit.bits 3) 116 (win data3 116 34) = true :=
  splitFact (i:=116) (n:=19) (m:=15) fact3Join_116_135 fact3Join_135_150 (by rw [fact3Length]; decide)
theorem fact3Join_154_162 : Memo.valid (kit.bits 3) 154 (win data3 154 8) = true :=
  splitFact (i:=154) (n:=3) (m:=5) fact3_154_157 fact3_157_162 (by rw [fact3Length]; decide)
theorem fact3Join_150_162 : Memo.valid (kit.bits 3) 150 (win data3 150 12) = true :=
  splitFact (i:=150) (n:=4) (m:=8) fact3_150_154 fact3Join_154_162 (by rw [fact3Length]; decide)
theorem fact3Join_165_179 : Memo.valid (kit.bits 3) 165 (win data3 165 14) = true :=
  splitFact (i:=165) (n:=6) (m:=8) fact3_165_171 fact3_171_179 (by rw [fact3Length]; decide)
theorem fact3Join_162_179 : Memo.valid (kit.bits 3) 162 (win data3 162 17) = true :=
  splitFact (i:=162) (n:=3) (m:=14) fact3_162_165 fact3Join_165_179 (by rw [fact3Length]; decide)
theorem fact3Join_150_179 : Memo.valid (kit.bits 3) 150 (win data3 150 29) = true :=
  splitFact (i:=150) (n:=12) (m:=17) fact3Join_150_162 fact3Join_162_179 (by rw [fact3Length]; decide)
theorem fact3Join_116_179 : Memo.valid (kit.bits 3) 116 (win data3 116 63) = true :=
  splitFact (i:=116) (n:=34) (m:=29) fact3Join_116_150 fact3Join_150_179 (by rw [fact3Length]; decide)
theorem fact3Join_77_179 : Memo.valid (kit.bits 3) 77 (win data3 77 102) = true :=
  splitFact (i:=77) (n:=39) (m:=63) fact3Join_77_116 fact3Join_116_179 (by rw [fact3Length]; decide)
theorem fact3Join_0_179 : Memo.valid (kit.bits 3) 0 (win data3 0 179) = true :=
  splitFact (i:=0) (n:=77) (m:=102) fact3Join_0_77 fact3Join_77_179 (by rw [fact3Length]; decide)
theorem fact3Join_179_185 : Memo.valid (kit.bits 3) 179 (win data3 179 6) = true :=
  splitFact (i:=179) (n:=3) (m:=3) fact3_179_182 fact3_182_185 (by rw [fact3Length]; decide)
theorem fact3Join_188_194 : Memo.valid (kit.bits 3) 188 (win data3 188 6) = true :=
  splitFact (i:=188) (n:=3) (m:=3) fact3_188_191 fact3_191_194 (by rw [fact3Length]; decide)
theorem fact3Join_185_194 : Memo.valid (kit.bits 3) 185 (win data3 185 9) = true :=
  splitFact (i:=185) (n:=3) (m:=6) fact3_185_188 fact3Join_188_194 (by rw [fact3Length]; decide)
theorem fact3Join_179_194 : Memo.valid (kit.bits 3) 179 (win data3 179 15) = true :=
  splitFact (i:=179) (n:=6) (m:=9) fact3Join_179_185 fact3Join_185_194 (by rw [fact3Length]; decide)
theorem fact3Join_197_203 : Memo.valid (kit.bits 3) 197 (win data3 197 6) = true :=
  splitFact (i:=197) (n:=3) (m:=3) fact3_197_200 fact3_200_203 (by rw [fact3Length]; decide)
theorem fact3Join_194_203 : Memo.valid (kit.bits 3) 194 (win data3 194 9) = true :=
  splitFact (i:=194) (n:=3) (m:=6) fact3_194_197 fact3Join_197_203 (by rw [fact3Length]; decide)
theorem fact3Join_206_212 : Memo.valid (kit.bits 3) 206 (win data3 206 6) = true :=
  splitFact (i:=206) (n:=3) (m:=3) fact3_206_209 fact3_209_212 (by rw [fact3Length]; decide)
theorem fact3Join_203_212 : Memo.valid (kit.bits 3) 203 (win data3 203 9) = true :=
  splitFact (i:=203) (n:=3) (m:=6) fact3_203_206 fact3Join_206_212 (by rw [fact3Length]; decide)
theorem fact3Join_194_212 : Memo.valid (kit.bits 3) 194 (win data3 194 18) = true :=
  splitFact (i:=194) (n:=9) (m:=9) fact3Join_194_203 fact3Join_203_212 (by rw [fact3Length]; decide)
theorem fact3Join_179_212 : Memo.valid (kit.bits 3) 179 (win data3 179 33) = true :=
  splitFact (i:=179) (n:=15) (m:=18) fact3Join_179_194 fact3Join_194_212 (by rw [fact3Length]; decide)
theorem fact3Join_217_223 : Memo.valid (kit.bits 3) 217 (win data3 217 6) = true :=
  splitFact (i:=217) (n:=3) (m:=3) fact3_217_220 fact3_220_223 (by rw [fact3Length]; decide)
theorem fact3Join_212_223 : Memo.valid (kit.bits 3) 212 (win data3 212 11) = true :=
  splitFact (i:=212) (n:=5) (m:=6) fact3_212_217 fact3Join_217_223 (by rw [fact3Length]; decide)
theorem fact3Join_226_236 : Memo.valid (kit.bits 3) 226 (win data3 226 10) = true :=
  splitFact (i:=226) (n:=4) (m:=6) fact3_226_230 fact3_230_236 (by rw [fact3Length]; decide)
theorem fact3Join_223_236 : Memo.valid (kit.bits 3) 223 (win data3 223 13) = true :=
  splitFact (i:=223) (n:=3) (m:=10) fact3_223_226 fact3Join_226_236 (by rw [fact3Length]; decide)
theorem fact3Join_212_236 : Memo.valid (kit.bits 3) 212 (win data3 212 24) = true :=
  splitFact (i:=212) (n:=11) (m:=13) fact3Join_212_223 fact3Join_223_236 (by rw [fact3Length]; decide)
theorem fact3Join_242_252 : Memo.valid (kit.bits 3) 242 (win data3 242 10) = true :=
  splitFact (i:=242) (n:=5) (m:=5) fact3_242_247 fact3_247_252 (by rw [fact3Length]; decide)
theorem fact3Join_236_252 : Memo.valid (kit.bits 3) 236 (win data3 236 16) = true :=
  splitFact (i:=236) (n:=6) (m:=10) fact3_236_242 fact3Join_242_252 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_256_262 : Memo.valid (kit.bits 3) 256 (win data3 256 6) = true :=
  splitFact (i:=256) (n:=3) (m:=3) fact3_256_259 fact3_259_262 (by rw [fact3Length]; decide)
theorem fact3Join_252_262 : Memo.valid (kit.bits 3) 252 (win data3 252 10) = true :=
  splitFact (i:=252) (n:=4) (m:=6) fact3_252_256 fact3Join_256_262 (by rw [fact3Length]; decide)
theorem fact3Join_236_262 : Memo.valid (kit.bits 3) 236 (win data3 236 26) = true :=
  splitFact (i:=236) (n:=16) (m:=10) fact3Join_236_252 fact3Join_252_262 (by rw [fact3Length]; decide)
theorem fact3Join_212_262 : Memo.valid (kit.bits 3) 212 (win data3 212 50) = true :=
  splitFact (i:=212) (n:=24) (m:=26) fact3Join_212_236 fact3Join_236_262 (by rw [fact3Length]; decide)
theorem fact3Join_179_262 : Memo.valid (kit.bits 3) 179 (win data3 179 83) = true :=
  splitFact (i:=179) (n:=33) (m:=50) fact3Join_179_212 fact3Join_212_262 (by rw [fact3Length]; decide)
theorem fact3Join_266_275 : Memo.valid (kit.bits 3) 266 (win data3 266 9) = true :=
  splitFact (i:=266) (n:=3) (m:=6) fact3_266_269 fact3_269_275 (by rw [fact3Length]; decide)
theorem fact3Join_262_275 : Memo.valid (kit.bits 3) 262 (win data3 262 13) = true :=
  splitFact (i:=262) (n:=4) (m:=9) fact3_262_266 fact3Join_266_275 (by rw [fact3Length]; decide)
theorem fact3Join_278_285 : Memo.valid (kit.bits 3) 278 (win data3 278 7) = true :=
  splitFact (i:=278) (n:=3) (m:=4) fact3_278_281 fact3_281_285 (by rw [fact3Length]; decide)
theorem fact3Join_275_285 : Memo.valid (kit.bits 3) 275 (win data3 275 10) = true :=
  splitFact (i:=275) (n:=3) (m:=7) fact3_275_278 fact3Join_278_285 (by rw [fact3Length]; decide)
theorem fact3Join_262_285 : Memo.valid (kit.bits 3) 262 (win data3 262 23) = true :=
  splitFact (i:=262) (n:=13) (m:=10) fact3Join_262_275 fact3Join_275_285 (by rw [fact3Length]; decide)
theorem fact3Join_289_300 : Memo.valid (kit.bits 3) 289 (win data3 289 11) = true :=
  splitFact (i:=289) (n:=5) (m:=6) fact3_289_294 fact3_294_300 (by rw [fact3Length]; decide)
theorem fact3Join_285_300 : Memo.valid (kit.bits 3) 285 (win data3 285 15) = true :=
  splitFact (i:=285) (n:=4) (m:=11) fact3_285_289 fact3Join_289_300 (by rw [fact3Length]; decide)
theorem fact3Join_306_323 : Memo.valid (kit.bits 3) 306 (win data3 306 17) = true :=
  splitFact (i:=306) (n:=10) (m:=7) fact3_306_316 fact3_316_323 (by rw [fact3Length]; decide)
theorem fact3Join_300_323 : Memo.valid (kit.bits 3) 300 (win data3 300 23) = true :=
  splitFact (i:=300) (n:=6) (m:=17) fact3_300_306 fact3Join_306_323 (by rw [fact3Length]; decide)
theorem fact3Join_285_323 : Memo.valid (kit.bits 3) 285 (win data3 285 38) = true :=
  splitFact (i:=285) (n:=15) (m:=23) fact3Join_285_300 fact3Join_300_323 (by rw [fact3Length]; decide)
theorem fact3Join_262_323 : Memo.valid (kit.bits 3) 262 (win data3 262 61) = true :=
  splitFact (i:=262) (n:=23) (m:=38) fact3Join_262_285 fact3Join_285_323 (by rw [fact3Length]; decide)
theorem fact3Join_334_353 : Memo.valid (kit.bits 3) 334 (win data3 334 19) = true :=
  splitFact (i:=334) (n:=9) (m:=10) fact3_334_343 fact3_343_353 (by rw [fact3Length]; decide)
theorem fact3Join_323_353 : Memo.valid (kit.bits 3) 323 (win data3 323 30) = true :=
  splitFact (i:=323) (n:=11) (m:=19) fact3_323_334 fact3Join_334_353 (by rw [fact3Length]; decide)
theorem fact3Join_400_445 : Memo.valid (kit.bits 3) 400 (win data3 400 45) = true :=
  splitFact (i:=400) (n:=25) (m:=20) fact3_400_425 fact3_425_445 (by rw [fact3Length]; decide)
theorem fact3Join_353_445 : Memo.valid (kit.bits 3) 353 (win data3 353 92) = true :=
  splitFact (i:=353) (n:=47) (m:=45) fact3_353_400 fact3Join_400_445 (by rw [fact3Length]; decide)
theorem fact3Join_323_445 : Memo.valid (kit.bits 3) 323 (win data3 323 122) = true :=
  splitFact (i:=323) (n:=30) (m:=92) fact3Join_323_353 fact3Join_353_445 (by rw [fact3Length]; decide)
theorem fact3Join_474_569 : Memo.valid (kit.bits 3) 474 (win data3 474 95) = true :=
  splitFact (i:=474) (n:=70) (m:=25) fact3_474_544 fact3_544_569 (by rw [fact3Length]; decide)
theorem fact3Join_445_569 : Memo.valid (kit.bits 3) 445 (win data3 445 124) = true :=
  splitFact (i:=445) (n:=29) (m:=95) fact3_445_474 fact3Join_474_569 (by rw [fact3Length]; decide)
theorem fact3Join_592_643 : Memo.valid (kit.bits 3) 592 (win data3 592 51) = true :=
  splitFact (i:=592) (n:=44) (m:=7) fact3_592_636 fact3_636_643 (by rw [fact3Length]; decide)
theorem fact3Join_569_643 : Memo.valid (kit.bits 3) 569 (win data3 569 74) = true :=
  splitFact (i:=569) (n:=23) (m:=51) fact3_569_592 fact3Join_592_643 (by rw [fact3Length]; decide)
theorem fact3Join_445_643 : Memo.valid (kit.bits 3) 445 (win data3 445 198) = true :=
  splitFact (i:=445) (n:=124) (m:=74) fact3Join_445_569 fact3Join_569_643 (by rw [fact3Length]; decide)
theorem fact3Join_323_643 : Memo.valid (kit.bits 3) 323 (win data3 323 320) = true :=
  splitFact (i:=323) (n:=122) (m:=198) fact3Join_323_445 fact3Join_445_643 (by rw [fact3Length]; decide)
theorem fact3Join_262_643 : Memo.valid (kit.bits 3) 262 (win data3 262 381) = true :=
  splitFact (i:=262) (n:=61) (m:=320) fact3Join_262_323 fact3Join_323_643 (by rw [fact3Length]; decide)
theorem fact3Join_179_643 : Memo.valid (kit.bits 3) 179 (win data3 179 464) = true :=
  splitFact (i:=179) (n:=83) (m:=381) fact3Join_179_262 fact3Join_262_643 (by rw [fact3Length]; decide)
theorem fact3Join_0_643 : Memo.valid (kit.bits 3) 0 (win data3 0 643) = true :=
  splitFact (i:=0) (n:=179) (m:=464) fact3Join_0_179 fact3Join_179_643 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_643

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

namespace EflAux0290
def unroll8 : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % 65536) :: unroll8 n (z >>> 16)

def unbox8 : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, z =>
    let h := z % 65536
    unroll8 h (z >>> 16) :: unbox8 n (z >>> (16 * (h+1)))

end EflAux0290
open EflAux0290 (unroll8 unbox8)
def p43_0 : List (List ℕ) := unbox8 10 0x4c000100e100010107000100b8000101900001007300010034000100630001010c000100270001
def p43_1 : List (List ℕ) := unbox8 11 0x10d0001006a0001005b00010159000100450001001a0001005c0001003e00010005000100590001003d0001
def p43_2 : List (List ℕ) := unbox8 11 0xc60001003d000101640001003000010161000101060001005400010016000100310001005f0001004a0001
def p43_3 : List (List ℕ) := unbox8 10 0xde0001013500010105000100ad0001012c00010113000100c00001002c000100530001004a0001
def p43_4 : List (List ℕ) := unbox8 9 0xca000102820001027c0001025b00010047000101da000100e9000100c5000100350001
def p43_5 : List (List ℕ) := unbox8 11 0xbd0001008c0001012800010066000100510001006c000100350001007500010047000100060001002b0001
def p43_6 : List (List ℕ) := unbox8 11 0x10e0001004c000100f70001012e000100990001003b0001005f000100e1000100c500010010000100270001
def pack43 : List (List (List ℕ)) := [p43_0, p43_1, p43_2, p43_3, p43_4, p43_5, p43_6]
theorem length43 : pack43.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open EflAux0290 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p42_0 : List (List ℕ) := unbox8 14 0xb500130002004100b8001d000300c100c0000200c000b1000200b800160002010c0013000200d400450002010c00b200020022002b000200b1008e0041000300b50021003f000300a3004c0002006300410002001d00450002
def p42_1 : List (List ℕ) := unbox8 13 0xc700c0000200c200db00020016001a0002003e003d00020042005b0002003e00210002003d005c000200c0001a000200db000a00020057007700020054005e0002004f001a0002005c00110002
def p42_2 : List (List ℕ) := unbox8 10 0xcc00bb0002005f004a000200c70091000200710031000200c6003000570003008800cf000200c0007c0002005e005400020013002a0002005700160002
def p42_3 : List (List ℕ) := unbox8 12 0xc7004a0002004c00c7000200de00460002004a01d5000200de003b0002001e0106002c00030113011e0002012d00e600cb0003010600c7000200c0007e00460003006500500002004c002c0002
def p42_4 : List (List ℕ) := unbox8 14 0x1cc01a9000200ca01030002010300fa0002010e01cc004d0003010300cb0002010200cb0002004001020002010e0193000200fa00c40002013200fb00e90003010e004100c5000300fa00c50002022000e80002010200460002
def p42_5 : List (List ℕ) := unbox8 13 0xbd00b9000200b9002b0002004d0075000200cb00740002001000510002001e004d0002006700020002004d005100020010000600020047001e0002001000390002004b00620002008400130002
def p42_6 : List (List ℕ) := unbox8 13 0xd000b70002009900ac000200f500d00002006900bb000200ad0097000200d500990002004c00b700bb0003004c006900020127003b006b00030001003400020035005d000200100025000201cc01a90002
def pack42 : List (List (List ℕ)) := [p42_0, p42_1, p42_2, p42_3, p42_4, p42_5, p42_6]
theorem length42 : pack42.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open EflAux0290 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p41_0 : List (List ℕ) := unbox8 5 0x1db00d400b80041001d000501db002200130021001d000501ea00a300d400c1000400c0002b0022000300b800b10034001d0004
def p41_1 : List (List ℕ) := unbox8 5 0x2210022002100030238003e002100030221004200110003001a001d004500030011005c00570003
def p41_2 : List (List ℕ) := unbox8 4 0x21d00bb005f005e00450005021d002a003d0003021d00cc00120003004a007c00120013001d0005
def p41_3 : List (List ℕ) := unbox8 5 0x1e0002c01060053001e000501e000c000160046001e00050238008900c0002c001d000500e6004a00c700cb0004005300cb00c00003
def p41_4 : List (List ℕ) := unbox8 5 0x10e01e20103000301da01e200fb000300c4023e004c00030236022000fa0003010300fb00c500ca00e90005
def p41_5 : List (List ℕ) := unbox8 5 0x22700b9001000030272002b000600030010021f005100030074021f00100003006c022700130003
def p41_6 : List (List ℕ) := unbox8 4 0x266004c00690003022100350001000300bb022b002500010004022b022100b700100004
def pack41 : List (List (List ℕ)) := [p41_0, p41_1, p41_2, p41_3, p41_4, p41_5, p41_6]
theorem length41 : pack41.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open EflAux0290 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p33_0 : List (List ℕ) := unbox8 22 0xd400b80002023701200002010c0119000201280054000200de00330002001a0035000200bc0043000200c100c600020040008d0002010300f200020113010500020054003d0002002b00c60002003200130002004a002e0002001000010002001700060002000800330002002e00b70002006a003800020046002c0002003900290002
def p33_1 : List (List ℕ) := unbox8 27 0xbf00b7000202390122000200b400cf000200b4006f000200060064000200be00100002010200c5000200cb001a0002004f0024000200010006000200ec002e000200c400c80002011600b7000200d200b50002011600a7002e0003000d0024000200cf004b000200c2006e0002004a001b000200b300570002003d003600020046009d000200f400d50002010c003d00020029000c000200b400540002001000060002
def p33_2 : List (List ℕ) := unbox8 27 0xd400b80002011701090002005f0069000200d50116000200c001010002010200c5000200f700d2000200bc0043000200b700210002006a0220000200cb0095000200c100c6000200c50153000200590013000200d40025000200c40011000200c00041000200d500b6000200cc00210002011600b70002007600b7000200cc003a000200b800ee00020022004b00020100002200020011002700020016002d0002
def p33_3 : List (List ℕ) := unbox8 27 0xce00be000201e200d40002010c01190002012800540002006300b6000200a30048000200c00101000200c000480002004a00bf0002011700270002003b0006000200bf00b50002004f0048000200d300570002004c00690002000b005400020041005700020055003c0002004a002e000200cc0021000200b800ee00020022003f0002000b00360002003d00360002003f00590002000600370002000800010002
def p33_4 : List (List ℕ) := unbox8 26 0xd300c20002004c0050000200db00cf0002002a01060062000300cc00bb0002010000c3000200ba0113000200ba0054000200c000c70002004a002200020054003d00020059005c00020152010d00020006005b000200cc005a0002000000650002000700000002007100ba0002000400320002005b00420002006c00130002001100000002004f0048000200d3005700020045005f0002002400210002
def p33_5 : List (List ℕ) := unbox8 31 0x10c011900020058005a000200ad005d00020010004e000202270103000200ac0021000200c100c6000200c000c70002004f0022000201980052000200d40025000200d50097002b000300d2009c00020058003e0002013100d5000200db001c000200d30097000200c000500002000c000500020087005200020025000c0002008600530002004f00240002005b0042000200210017000200c60011000200d2005b00020022003f0002003f00590002001100240002002b00160002
def p33_6 : List (List ℕ) := unbox8 33 0xc900c50002022701030002006a0220000200c30065000200c000c70002010a00ee002f0003011200ec0002003d0028000200fc00db00270003006e000a00020006002f0002012300a4002c000300900051000200c200ca0002003b002700020054003d000200320028000200d300970002000c00050002005700160002005b0042000200fe00900002002100480002004f0048000200d3005700020022003d0002004a00dd000200c2006e0002004a001b0002004a002100020006000300020001002c0002000800010002
def p33_7 : List (List ℕ) := unbox8 31 0xd500b90002004c005000020227010300020044005e0002010600c70002010300cf000200b900cb00cf000300c600680002010a01000002012c00000002015300d5000200ba01130002011301050002003b00da000200dd0114000200ba00540002003b00cf00020028003e0002015201340002006800b9000200c600a4000200c000c7000200cb001a00020152010d0002000000650002005300cf0002010d00500002001100000002002400bf00020011002400020046002c0002
def p33_8 : List (List ℕ) := unbox8 31 0x1280054000200db00cf0002003d00fe000200f7002c0002004000de000200880050000200ca0075000200bb0011000200e600ca0002019700e200020053006200020157007c00020040008d000201c4005f00020044005e000200ab005f00020050003d000201130105000200c000c7000200080057000200c00050000200860053000200bb0054000200bb00530002005700160002001d0048000200c600c500020045005f0002004a001b0002003d0008000200ca00940002
def p33_9 : List (List ℕ) := unbox8 30 0x11d00ce000201170109000200bd00f50002014300bd000201170034004d000300c500fc000200cb0095000200c400fd0002012c009a00410003009400ce0002013200b6000200c600b7000200fa013c0002004c00cb0002004d00ca0002005200bc000200c100bc000200c100c60002005300bd000200c500cf0002010300cf0002015300d5000200c000c70002005300cf000200d500b60002011600b7000200c600c50002004100b7000200f400d5000200ca00940002
def p33_10 : List (List ℕ) := unbox8 33 0xc700d90002022701030002001000430002010900c7000200d200b7000200c00101000200d50051000200be001000020126012b00be0003010200c5000200340021000200cb0102000200b50003000200f700d2000200c40021000200bc0043000200b70021000200d500290002006a02200002007600b7000200d200b5000200c700a50002011d00dc0002003b000d0002009b0069000200fb00c5000200cb004c0002001000a3000200a1005b000200b700470002002200190002000d00460002001100270002
def p33_11 : List (List ℕ) := unbox8 31 0x5000ed0002010e00bf000200ea003f000200c300cb000200cd00b900020051004d0002010400c3000201c8010a0066000300630078000200990064000200740047000200dd00d0000200d00189000200030066000200610028000200370066000200c1005100020062000b000200710031000200bd004d000200a30048000200020037000200c400cf0002005000280002003f006c00020063004e000200100003000200350063000200bf006f00060003001700060002001000060002
def p33_12 : List (List ℕ) := unbox8 33 0x2370120000200bb00690002005f00690002011a0034000200d501160002000f00d5000200ee00fb00cf000301af003b00020140010d010b00030134002b0091000300d0005b000200d600550002011a00e5000201140055000200bd000f0002012100ac000200d000b70002010b005900ac00030065004f000200fb00c50002001000a30002004c00cb000200c5005200020010005d000200570016000200df00b70002011600b7000200b5006300020035006300020035002d00020045005f0002003f00590002002b00160002
def p33_13 : List (List ℕ) := unbox8 33 0xd100bd0002023701200002007f001e0002001f006b0002011400da000200bb003b000200d000500002008e006f006c000300bb0069000200db0014000200bd00970002012e0045009700030079001400020033000200020052006000020114003a0002006b005d0002004c0050000200650033000201140055000200d000b7000200100025000200d500510002002700c50002005100a1000200c500520002015300d50002003b00da000200bb00540002004c006900020029000c0002001f003a0002000800010002
def p33_14 : List (List ℕ) := unbox8 39 0xba00cd000200c300cb00020006003f000202510028000200ce002b000200bd002c0002005b0066000200ce0074007900030017003c0002002401070002009500390002004b006200020051004d000200b600c30002007f001e0002008c003a00020058005a000200580075000200130035000200bd000f0002010400c3000200990064000200310002000200c400310002007400470002006600280002001a0035000200bd004d0002002b0010000200030070002c0002001a00700002009000510002005300190002011700b6000200d2005b00020022004b000200170006000200c400ba0002001000060002
def p33_15 : List (List ℕ) := unbox8 35 0x11701090002013d00310002005000ed000200960031000200b6009600020112009e0024000300db009e0002003f005c0002010e00bf0002000600690002006300bf000200a9005a0002021f00370002011b00d00002005c00cf000200b400cf000200bc00d0000200c1007a0002007500bc000200fc00190002011f01bd0069000300c300cb0002002600cb000200a200ab000200cb0063000200d20056000200d00050000200db00cf000200d600330002010400c3000200c3006f000200030066000200370066000200f700d20002000600030002
def p33_16 : List (List ℕ) := unbox8 30 0x25001150002024d0118000200ce00e0000200ba014e00020239012200020239014500e00003023d014b000202370120000200c900c5000201b00122000201e200d4000200cc00ea0002015a00e400c9000300d201a90002011701090002010c0119000200320117000200ba009000300003009c00ce000200cc00c500bc000301040032000200d40054000200d200960002002c0104000200c300cb000200d200560002010400c3000200bc0102000200fe0030000200d2009c0002
def p33_17 : List (List ℕ) := unbox8 21 0xbf00b7000200c800d6000200d100bd000200d300b4000200d500b9000201e200d40002011701090002010c0119000200c300cb000200cd00b9000200c600b7000200c100bc000200c100c6000200c500cf000200cc00bb000200c200ca000200c900c20002011700b60002010b00d4000200c400c8000200d200b50002
def pack33 : List (List (List ℕ)) := [p33_0, p33_1, p33_2, p33_3, p33_4, p33_5, p33_6, p33_7, p33_8, p33_9, p33_10, p33_11, p33_12, p33_13, p33_14, p33_15, p33_16, p33_17]
theorem length33 : pack33.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open EflAux0290 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p32_0 : List (List ℕ) := unbox8 27 0x2600cb00ce009000040229010e00d500ce00c60005000c00c60042002200110005002100ce00720016000400d500b5002100110022000501de001600410009001f0005000200b50037004a0001000500b5002e00060017001a00050051004300b5003000180005001f00b80016004000060005000100c40024002e0008000500b5002b0013003a0011000500b7003c002b00180021000500ba0011004a0017001a00260006004a00290033000c0004003300ca00290022002b00090006002900ca007c009b00410033003700070035002d00210026001a000500c100060033005b00240005002e002700300006000400b50010002e00260006000500270065002c001a000c0005000100b800130017002e000500ba002d001f002200100005000800ca009b00410037000500510047003800090002000500bc00020017002200060005
def p32_1 : List (List ℕ) := unbox8 38 0xb4004a0046000c0004000500b500c400c500460064002f000600bf0043004b005900b4003d000600c5000100c2003f00460017000600b70043001a004a001b000500c200cf004a0024002f000500bf000600b40037004b00240006005400cb0010004d00060002000600bf0033004a0054004d002e00060004004d004b004a001a0005000c005900b4003d00330005000c0044004b0021003a0004000600c50006004400570029000501ed004b004a001a001700050006004e004f002e0004000d000600cb003f0006000b002400100002000700b40054003a0006002f002400060033004a0029000c000400bf00b7005700c5003300050024000d0043002f003a00290006002e003f003200c5006e000c0006000200b50037004a0001000500b40001001a001b00240005002e0044004b002100040002000601ed004b0043000b0004000501f6004f007d0036003d000500b400c200b5004e0024000500c80059002e00360006000501ed0017003d002f00290005000c00b7000d004b0074001a0006002e0037001b0043003200060006003d00b3003a0054004d001a0006005900370036002100240005009400cb0044004d00060005003f00cb0010004d0006000200060233002f001a001b000c000500b5000c0006000b00100005022300b5001a001b00320005
def p32_2 : List (List ℕ) := unbox8 36 0x12800cc010900b600d200cb0006001300cb00b60070001700050220005b0016001d0027000500d400b8000300c80043002b0006005f0100009500d400c1003a003400070101003f009f00b700c6004b0027000700c600c500b600b500100005001300c500c6002500c0000500b800d5003b005900c80053000600c600b7005b002f00340043000600b600fe00d500130009000501de00b6003a009d000300220006010100c50025009500530017000600c50063001600410009001f000601de0025009500170016000500b800bc00220017003a00050022000900c000210016001d00060106003400b600b50010002f000600b7002d00170094002100090006010100c60003002500c00001000600cb003500c80043002b000500d500b50021001100220005002200b7002f003400430045001f000700030010005f00bc0027000500d500fd00b6009d002b000500c5006300fd00c8009d000501d800c00059005f00030005001300cb00c1003a0003000500cb004c001300210016000500d5006900170041001d002d000600d50063002d0011002200010006001000b700400027001f0005003a00b80063002f00220001000600c600c1004c00110022000500cb002100090041005f0017000600c1009f0013001000220005
def p32_3 : List (List ℕ) := unbox8 34 0x2330065006f0051000a000501ea0045004c0054003d000500b6004e002c00370025002b000600be003200c00027002b000500b80003009c0013000a0005005300cc003700c500270025000600bf00be0107006500590005000b00b800bf004f002b000500b8000a004a0022002c000500bf001300b600510019003c002c000700b600a1003200080027002b00060001005500320041002c00050032000b000600ce00840034000601df00c1004f0006000401f700bf004e00c1004a0034000600390048000a004e00410005002b0048002e001d0008000500c5009c00250056009e001b00210007005900560025003c001b0005004a00b50022002b000b000500be00160027002b0019000500b6002e0053000100030005002100ce00720016000400b80032002e0016003b0006000600b600cc003700c500250005002e00b80032001d001b002c000600070022001300b600510019003c002c0007000b00b50016001b0013000500410008003c00ce002c0016000600ce0055004e005100060005000a00c1000b0037003d003c0006000300b80001001d002c000500b8002b001900360008000500b500c100be004a002c0005
def p32_4 : List (List ℕ) := unbox8 38 0x1ea0045004c0054003d000501d4015300c3004200040000001d00cf0068006c004c0006005000c9001b0049004300060006004a000400650099004f00160006004900cc00c9005b003d000500c6000a007c003100c30004000601e100c200880031005e000501d5005b0007005f00590016000601e10038005c0050003d000500cf0032000a001a0004000500c9003100ad0022002a0042000601e40070005a000500530024000601e10068001b0062004c0032000601e1005400ad0022002a0042000600040099003e0012006a0005001300bb0038005c0050003d00210007001100c90049004300000006000601d5002a0021004c00120006000601e1004300240012001a00050016004c003d0050004a000500c9006800700000004a0005000500bb0038005c005000210006002200c30024005a001300380006021f0059002400210043000500c9002400d3005a00cc00050005001200ba00c20032000501e1005300cc005f00bb004c000600cf005e00530032004200050000004500c3005a0013000500c300a5004300590011000500c900990012006a0038000500c90024005400ad002200420006000000c00099004f00160005002a00c9001b00490043000000060007005b004a00420053001600040006005a0031001200c00004002100ba0006003200160005
def p32_5 : List (List ℕ) := unbox8 36 0x264008600580022002b000500b400c100d3005a00b500240006002100b50005001d00200036000600b5000d005a0037000c00250006006d00d2005200b50004005300d200ad005200b50005001c00c00050007d003e00230006006d00c00050007d003e001d0006003f003700b400c700500024000600b4000d0021000500230005006d005000d200170011002a000600510053000500500020000d0006004e00ac003f000d001000040006000c009d005200500010001d000600c100230058006c00200037000600c70037001c004e000c0011000600d200ad0004004f003700050053005d002a008c0021004e000600b50051005d003e00200005002a00c1003f005100170053001000070058003e003700220021001d0006008900a200d2003e0017001100060020002b0021004200b4002a000600200087006d005b003e00590006005200b50005002000360005002100c7001c0010000d0005000400c00016005c0011000500c1000d000500160036000500d300b10005005200160005000400b50017000d000c0005000c00c6004200220011000500b5002200da0005000400c0008c008600100023000500c00020003f0043000c000500c000c100b4004f0025000500d500b50021001100220005
def p32_6 : List (List ℕ) := unbox8 34 0x21c0065006f0001000a000500ca002000590028000c000501eb002000590028000c0005021c008f002800ab002c000500c2002800750048004200010027000700010021002800c50011000500c300c700ca00c800c500c0000600c500270032001a000300010006023f002f002100650039000500c30008006e004f003d0006000601db000a004f003d002c0006000601eb00c5003e0042002f00050027003b008a00c500080005000100c3003b0028001a00130006022000480084003d00210005021e026b004a007400210005021c009f00c900750042000501e400c200ca00450027000501e40011001a006f005b000500c30054001a00ca0006003b000600030084004f003e002f0005000c000300c200ca000100270006021e0032002100050011000a0006005100a400c2004f002c000500c30032005100420013002c0006003400c2002800c90005000a00060220007000390028001a002c00060227001d0022001a00130005003d00c00022003b002c0048000a000700ca00c9008a00c50008000c000600c2001a006f00050051005b0042000700c50084002100850032002f000602260059003b001b001300050220005b0016001d00270005
def p32_7 : List (List ℕ) := unbox8 44 0x1e5001e00c700de010600cf00000042000801d4004a00c0011600680044000601e00077009a004400c0003e000601d400d50105001600cf00460006002c00bf00cf0050004a000501e5015300cf00c30042000501e000d5003b0042002c000500aa004c00ba001600680005022000a60068001600420005023800cb006c00a6012d001a0006022000aa010600c6004c009c00060028009a004400c0003e0054000600bf001e002200890011003e000602330054004400c600d5000c000601d40016004c00890042000500cb00c3004a00d5002c0005022000ba004a000000d500050000001d00cf0068006c004c00060220001d00cf0068006c004c000600c000e600cf0020000400cf0024005e0053000c0005011e00cb00cf00b900c6000501f2001600d50020002c0005022d0054004400c600d5000c00060011003e002400c300cb001a004200070125003e00c300cb0042000501e000e900c3010300bf0005001d003e002400c300cb001a0006004c004a004400ba00220042000601060053000000160068000c0006001e00ba000000d50068000501eb00bf002200460024000502330050003e00cf00c000680024000700bf0016004a006c005300050028005400ba00c300cf0024000601e000aa00c6004c004a000500b900cf0065003b00c6000500d5001e00460000006c004c0006022000b0005300000016000c000601d4009a00cf00c6005e00c30053000700bf005300d5003b00cb004c000601e500c0006500bf00c7004c00060116001d012800cf00c700530006022d005400cf00c0006800240006
def p32_8 : List (List ℕ) := unbox8 35 0xc5005f00c000c7003b0005021d00c000c700a7004c00340006004c00cb004500bb0016003b0006021d0075001d004c002c003d0048000700cb008800440086001b0048000600cb007400400054003d0005021d004a008600530089003b0006022600fc002a001200530034000600c6001100700054005f002a0044000700c000310089004c002c00050071022000c60054004c000500cf0031007000500030002c0006001200cc005300e20040000500c500ab00cc00f200db002a000600cb00b800bb008d001e0012003d000700bb00b800460011001200480006001300ca001e0087005f000500c70030005f0011003d0013000600cc00c500ca0030002a00310013000701ea0045004c0054003d000501d5002a008700890011003b0006021d00bb00ca00c700b8000500bb006c00db007e0011004500060030003100cc007c001d0040000600bb001e004a005e00890011000601ea010500ab00110085004000060089002a00310040001600050226007400400054001b000500880046005e00cf00c6003d0006022600c600500071004a0040000600cf006c00db007e00110045000600c70086005300c50089003b0006001300c70044003d0004000800cf00bb008d0057001200060016004c003d0050004a0005
def p32_9 : List (List ℕ) := unbox8 42 0xd400fa0116009a01020095000602200041012a00c600fd000500c000cb00b7004000c4005200350007022900c600b700bd00ce0005022000d5012b00fc000400c0004d00c100bc00b700b6000600c0005200c700c100b60005004c014300d500d400c1000500d5015800c6010300d4004c000600d4011700fb009b00ce00fd004000070052003500ce00cb00c400b6000600c5015800e800d4009a000500c500fb009b00ce00fd0040000601d500d400ca003b00e8000500c5010200cf00d400cb000500b7012400c4010100fd000500c400fa0116009a01020095000601d4003500c500f500cf0052004c00070047003400cf00f500c50052000600c100b7004000c40052000500bd012400c4010200fd000500c0003500b600bd004d004100060229010e00d500ce00c600050101012d010700ca010000c500060102003b00b700ca00530095000600ce00f400b700c40053009500060046005200c700d400bd000500c0012c00ca00c400c1000500d500f500cb00f40046000500bd00ce003b004c0046000500bc00d5009500cf00410005004000fa00350116009a0102009500070117004d010000d4004c00ce00060052010000c4003400b6000500c401070047004d00bd00cf000600d5004d00c100bc00c700b60006004700c001030095011d003400d4000700ce00fb0125009500c1000500c1005200c5004d00b7000500d5005300c6011600e900340006010000ce00cf0053004c0005010000c400fd00cf00d40005
def p32_10 : List (List ℕ) := unbox8 42 0x10003b00c000c7005300460006022200530069004d0027000501db01030104004000230041000600cb0041001000230043000d000600d500bc00b5001f00a50021000600b70003010c006a00ac0035000600b700220102010c006a00ac0035000700c0004d0109005b0019001c0022000701e400b50076004d004c00210006022700c7008e002100c00011000601db00d2001c0021000d00290006022000460040001100030021000600cb00e8010300230041000501db004d0109005b001c0022000600be00bc00c700c400b50005004300b7005b00460011001d000600c500ed00c7001000110005017b010300b700d200210019000600be017700b7001f00c000030006002200c500c000c4004d000500b700470040004300030005001000b50034001d00270019000600b500d5001c00690029004d0006001d010400350051000d000500c7004d0041003500c5002b000600d200be00bc004b005b000500be00cb001100bc0023000500d500e100c700c50069000500ed00ca00b500a500c0000500c000690010006a0027000d000600290102010f010c006a00ac0006004600c70053001c004b001f0006004d003b00b500d20023000500b700c000c7005300460005003b00c70053001c0043001f0019000700d2002500b7003b00350011000600220104003500230051000d00060023009b00d200760051001f0006000d00c700fa002100c000110006001100c000c70041004d0035000600cb006900d200c7004b005b000600b50022006a00d500210005
def p32_11 : List (List ℕ) := unbox8 37 0x228023d014500c30004023800c300c10051000402280013006f006d00060047000601d9004b001e006200390005022000020061006c00170005006d022d001500170013003500060003022d0017001300350005006200c400bf00bd0048000500cf00200069004100060005026e006d000300cf000200630006004e005100cd006f006c00050238006f006d000600480047000600c400b90062001000200006000600bd00200003006700480005003100640050000b001e000502380002005300470048000501d9007a00b30066006900390006023800370062001700020005023300350003004b00530017000600b90002006900480041000500bd00c10031005100b90063000600c402250047006d001500410006008400c30013001e00030005000b00bf000e0063006f000500d000aa00bf003500640095004e000701d90002008c003100630005002800c30013001e000600030006021f0003006900280035000501f100bd0062001a002800530006004800bd004b00620037000502200063002b0028000b0005002b0050004e005300280017000601f700060063002b0028000b0006023800410069004700ab001000060238004d0020001a00310033000600c4002800cb00c100bd00a600350007023800cb006c00a6012d001a0006
def p32_12 : List (List ℕ) := unbox8 36 0xd000bb00d5003a005900050238010800cb001d0052000500d0001600c50001005b0005022d005f00330001000400350006022000ac00350049002b000501d400bd00b700cb0016006b0034000700cb00d6005b00e800990055000600bb0269009300cf0001002b000600cb026400d6006500590004000600c500fb000f0049004f0005022b00d600e80099005500050034010b0033005d00040035000600b7000f0039000400490001000600d0002d00b70055004f000500b700d0000a005200b2000500c500ac001500520055004f0006000700cb00c5001d005200ac00060220005f004f0027003300bd0006011600c50114000100d5005b000600d60120011300150001000500d601080069004500c50055000601f7005900a30039002d0049000600690004001500b7004f002b0006022b006300070023001d000a00060001006b00d6001500160034000600b500d000f500cb00ac005f0006022000bd00d000b5000401f100930010002300270005006b001601080033000f00b70006001600bb0093003900230005011100cf00d600bb00160005022d00490065001d0027000100060055003300b700b200350045000600d501f7010e00c500b30052004c000701d400cb003a00b200350045002b00070220005b0016001d00270005
def p32_13 : List (List ℕ) := unbox8 32 0xbd005400d000d100bb004a000601d600d0001400690018001f004a000700c500bb006900bd00cb0045000601e00027001900290010000501d9002f00080010001e0005021c0065006f0001000a0005023d00d000020050006f003f000601e0007d00bb004a004c000500d000500065000800c50016001000070002000100d00052004c0010000601f700590055000c004300330006021c0035003a004b001f000500b70052000c005d005000050001003b00bb006c0060004c00060033000800bb005d004b00050230007000520001005f0010000601d60002001f0018000100270006022b00330043001600290005022a000200ac00650019000501d6007a0033001e00550002000600d0001f0016004c0033000500d000bb00d5003a00590005023000970061002900350005006c00b70016006000510002000600bb0016003f0051003a00290006021c00d500d1003a00590029000600d00034001f001800010027000601d9005400bd0034001600100006000c01f1006500540035000500290054006f005100160005021c003f0051003a00290005004a00290033000c0004
def p32_14 : List (List ℕ) := unbox8 32 0xce00c700cb00b90024000500a600b600d20084001000020006003500d6007d006600c7003c000602640051008f0047003f0005006400cb00c700510022002b000600ba005800c30031002800100006006400b600bd00c7004700050267007f0074004d002c0005022a00bd0058001a001700060006026c0227006c004b0024000500c300b6008400100002000500b600ab006600790024000500ba0044007300350009001e00240007026400b9007f0074004d002c0006023b00280009006c005b0005022a003100820028003c0005023b002400c3008600090074003c000700b900ba003c000f005b002400020007026700810013001a0047000502640066000f002b00020005023b00050017004b00090005022e026f0062000f005100020006023800f7002c00ba008c003c000600c4000200b900a0003a002c0006024800530070005b001e000500c300d6007d006600c700280006022700670022004d003900050264008600580022002b0005003100c400b900ba00a3003f000600c300620009007300710005021f00b60084001000020005001300cb00b6007000170005
def p32_15 : List (List ℕ) := unbox8 38 0xd60033005c00c70063002c006f000702280067000e00310050005b000600bc00cf00d600cb00b40005005b003700d0006300c300050220003300d2010e0063000500cf006600d000c100960042000600bf006600c7000f0112006f000602200063007a000f002c0112000600d200660067007500bc005a0006004200cf0067000e00310050005b0007021d009600ed0050000400d2000f0006005c0063000500bf0002009600d000b600d200a20024000800c300d6000600c7005a0024000600c700020096002600b600d2000600060003006f0069004b00b60026000701e200cb000f00bc0056000500bf01d7005a0093007a00cb000600c300d6004200cb00500005021d003700d0006300c30005006600b4000f0112006f000502330067007500bc00240005022001d7005a00cb006f000501ea000f0104001900c700330006006300c3005c00cb005a0002000601e2003100660069005c00960006021f00d000bc00030069000500b4010400db000600c300750006021d00b6001900cf0063000500c3005000b4003700c10042000600d600a9007500c7005c0056000600bc009800c300ea00fc005c000600c700cb005000630075000500b600bf002400cf0006000500b60063003700c100420056000601ea010e00bc00ed00630005005b00bf002400cf002c0005023d00d000020050006f003f0006
def p32_16 : List (List ℕ) := unbox8 38 0xcc011500e40102005600300006024100b40054010200320005024100cb00ba00d200560005022e00e40148012000cb0092000600d4022601a7010200fc0005023700c9005a00c5009c000500c900e4005600d200d80030000600c30148002c00ce005c00cc0006011f00a2009600ce00b4000500d2011700bc005a0090002c0006005400b601e2011500bc00cc00c500070239014e011e0032005a0119000601d80098011f00d800b4000500e600c500ba005600bc0005003600b400c9005a00c5009c00060228023d014500c3000402260119014800de012200050237023901b0012600da00540006023701a7011f0104010200fc0006022a00a400da00c900cb000500c500ce014e0032005a009c0006003800b6011900ba005600540006012800cc010900b600d200cb000600320117010400e6009c00bc00060056011700e400cc00d4000500c9014800fc002c00ce00cc000600c300a2011e003000cc0092000600e400c300d2003600320030000600d401190056002a00bc0054000601d800d20237023000c501190006022a012000c300ce00b400ba00060239015700b600d200300005017600c900ba005600bc005400060228005c00c3009200c50005002601db011900ec00d200a200b60007022801d80239011700c90005002600cb00ce0090000400c500fc011b010400b600d20006
def p32_17 : List (List ℕ) := unbox8 32 0xc2011100d7010200bb00cf0006022c00b700ce00bb00c60005022000b4011300cd00c10005021c019f00c600c30004021d00c800cc00d100ca0005021f00b900be00c200ce00ba0006022a00c200bc00be0004021d00cb00c400d200c20005021f00d100c000ce00c20005022a00bc00d400b900ce000500cd00c500c100ba00b700bc000600b6010600bd00d700b700b800b5000700b400c400c900c500cc00ca0006021d00d7010200b800bb0005021c00cb010e00d000d500c50006022100b700d600b900c700c5000600d700d400d500d100c400bd00cd000700d300d000d400b900ce0005010700d600c600c900be000500ce00c300ba00b500be00bf000600b400d300d000d100ba00cc000600b900b700b600c000c1000500b9010400cd00bc00c300ba0006021d00c0011400c900b600b4000600b600b500c000be00b400bf0006022000b600cf00c700ba0005021c00c200c300d200c700b40006022200c900c400cb00c10005022801d80239011700c9000500c5010200cf00d400cb0005010000c400fd00cf00d40005011e00cb00cf00b900c60005
def pack32 : List (List (List ℕ)) := [p32_0, p32_1, p32_2, p32_3, p32_4, p32_5, p32_6, p32_7, p32_8, p32_9, p32_10, p32_11, p32_12, p32_13, p32_14, p32_15, p32_16, p32_17]
theorem length32 : pack32.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open EflAux0290 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p22_0 : List (List ℕ) := unbox8 22 0x26f0264023d021d01f601de0006026f0265022201d4017700fe0006026502640228021d017b011300f30007026e026902640225021d00e1000602250223021e01f701f601ed0122011400930009026e0238022f022c0222012c011100b0007d0009026e024101f201e10153010b008c007c00790009026f026e02650264022201e30070005f0008026b0264022500890057004c000602220220021d00e200cf006a00440007026b02690265021e0111007800410007026402390237023601e70086007f003f00080269023e023601f301f000e100480042002d000902690225010800e2003c003800290007024102270225021e00fc00d8007500270008026e026b02400222010b004d0038002600080265026401e7017700cc006400250007026b0248023601f701de004700240007017600f900f200c000ba00b6004d0039001d0009026b02230103010100ca00b1003900190008026b023e022e00fb0069002400190007026b0269023d022501ef009b00080007
def p22_1 : List (List ℕ) := unbox8 20 0x26f02640232022c022702240220000702680265022f022702240220021f0007026b026902650222010200c1007d0007026f02650224022300a600770006026e02640225022200a700760006026e026902640244021f009300690007026b0260025c02280222021c004e0007022001e100d300cd00b400980068005e004d00090224021d01f201e000c3008b00730051004d0009026f021f011500c200b500b00044000702690244014300cf00a700a500a4006d006c0043000a0264022301e40157007c0069004d003e0008026e02270225021f019f010000430039000802290228011900e600b30074006a0064003f0039000a026f026b0265021e00cd004300370007026e0268022201760045003e0031000702480227021d021c01530106006c002a0008026b023e022e01e00153008300240007026f021c00d300c900c60044003e000c0008026b0264022d021c00ad003300070007
def p22_2 : List (List ℕ) := unbox8 23 0x26b02650238022e0224021f0006026e02640260022f022500de0006026b023302250221021f021e00c50007026e02650264025c01cc011600c50007026b023e022f022e0221011300c20007026b02640226021d021c00ba00880007026e02680264023301f000770006026b02440238022c0225022000710007026e026b01e001d8011b00e000ca00c3006e0009026e02690227021d00bb00480006026b0233021e01ea010a004500060269025e021c01e100cb00c600500048003e000902640238021d01ea0106008600850053003800090260022e012100c900c5009c00710068005e005a0034000b026902640258025502250059002f000702640237022e022c02260223008a002a0008026002480244021d021c01f00117004500390029000a026e0265023d021e00fa00f2006d00270008026b0269023d021e007700270024000702680265023d022502240221021f002100080264023e022000d500bb00700045002900210009025c0258022e00ec00d800750043003200030009026e026b022d021e01e300d5008a00000008
def p22_3 : List (List ℕ) := unbox8 23 0x2650264025c023e022c0220021c011100cf0009026b02650244023e022600f400c40007026b02640248015300c600c10006026f0264023f022701d800c200c00007026f026b022f0222022101ec00bd00b50008026902640237022801f301770143005b0008026902640244022401e801d9013c00f400590009026f026901e7010700fe00fb00520007026b0265025e021e021c012400510007026f0264023d01e800e700a7004d0007026b025e017b012500fd00b7004b0007026502410226010c00fc008b003d0007026f022802270224022000760073003d0008026f026b02650224010b0094004700340008023d022601da019f01030082003400290008026502640236022901e70070002500070254024402360232022801d5011b00bd00690025000a025c025801930177011d010f00fc00f3001f0009026b0227021e021c010f0041001f0007026b0264025e01f0003a001c0006026f02690226021e0158012b00190007026902480237022c010c00230017000702650240022402220221004100090007
def p22_4 : List (List ℕ) := unbox8 23 0x269026802650244024102280226010c0008026b0264022200fb00e800c10006021f021e01f701f6010d010500c100be00b400090269026501e2010300d200c700a100070232022901da00ef00c600c100a4007d004c0009026902440236021f00c400bf00a30086006f004b000a026b0264022301ec008f00770042000702410227021e01f401ef01ed0087006e003600090264022902280226008600730069004a00340009026b0223022201e400f9004a002b0007026b0264026002230220008a002a0007026b02680264023e01e901cc00280007026b0229022701e801cc00fb00b4002800080265026402370236022201e600250007026b0265023e022200fe00f900250007022300fb00a4005a004e004b0043003f0023000902690241010000fb008d006a0052003e001f000902360227022600c600c100c00022001d0008026b02680264022700990036001c0007026b0260023d01f40157010300da00b1004f0019000a0269023d0220010f00bf006800280018000802560233021e01e200fa00f9001000070265021f021e00ff008b0087005800020008
def p22_5 : List (List ℕ) := unbox8 20 0x26f026e0265023b023a023302320007026e0267026502380236022b02290007026b02690267022600f4000502690241023a0225022300f000d50007026b0241023e0229022801ef008a0007026f0267022100f000c9007600060268023d02210220021f017700710007026e026b0235023002250220006e0007026f0268022d022a021f00530006026f0267022701ef008c00740045000702650238022f022e0227008400510045000802690260025e023d0073004d004700450008026f02340223017b014800f600d7003f0008026e024d0239022a022300ed00c90045003f0009026f026e026b026002280126011f0064003b0009026e0258022e022900d600bf0061002e0008026b0240023402330221006c00140007026b026700fc00c700c30077006c000f0008026f0268022a0105006d000d000602690265023a023701df014e00b700080008
def p22_6 : List (List ℕ) := unbox8 23 0x265025e025802370220021d01e501e30008026f02670264022b021d01f401e2000702690265023802350233022501160007026e026c0264022100fb0005026c026502640238022c00f30006026e026402270226022500e20006026c0268026702640256023e0237022900d50009026f026b0268023b00fb00a10006026f02410235021f021d00fe009a0007026b026901e001d7012600f4005e0007026f026c026b025e0235011000490007026c026b02580231022701e600470007026f026c022d022000fa00430006026f0267025e02260177003f000602650264025800fb0049003f0006026e02680267024101d7017700310007026e026c0269022f0223002d0006026e025c021f01320058004500280007026c02650221021f021d002100060265022700d500b5005b004100210007026f026701ec00c5001c0005026f02640221021d00bf00150006026c0269026402230059000a00010007
def p22_7 : List (List ℕ) := unbox8 22 0x26f026e026c0267026502640006026f026e0265023b023a023302320007026e0268023a0237022a00c500a3009d0008026b026502350230022c021c01f200780008026b026702260222021c00750006026e026902300220008c00720006026c026b0268022b022000f00086006f0008026c022d022601f100e800d7008b00510008026b00fe00e800da00b1008c00790078006b00680051000b0267023802360234022b0113010e004a0008026c026702210132006e004c00330007026f022d022200da0050004b00330007026f0264023d023700b800850051002f0008026e0269026702360177002b0006026802670264023d02270220010d00290008026f026c026b023e01f201d900a300270008026e026c0268026701e0003f002300070269026802350234022d022c001d000702690264025c023e0220021c00f70074001b000902650264023701f700b7003500120007023a02360221014e00e100d60004000702670264023f022b0222022100b500020008
def p22_8 : List (List ℕ) := unbox8 21 0x2670264026002580233022001ed0007026e02640260022f022500de0006026e026c023e02330223011700a30007026c026802250220021f011d0087008600080269026402410238022d022500af008a007a0009026f02680241023b008700740006026802640234022f022e022000710007026f026e023e023b023a0232007d00630008026e0267023600bc007000550006026f026002300228022700b9006400530008026e0260025e022d022800ed00500007026c0269023b023300f2007100470007026e026c0269026700ef003a0006026e0268025801e000c300a30087007a00260009026402330223022001580073003700250008026e0267023f02340078004d00200007026c023f023d023b00f7008a001700070269026701f300710048003f0017000702640254023201d50158014c010c010700690010000a02680255023401ea006d00580028000f00080258022f021f01f100bd009d0079003a002800100003000b
def p22_9 : List (List ℕ) := unbox8 22 0x26f026e026c0267026502640006026c02680258022c022701f001e80007026f02690241023b0235010700f60007026f026b024402390228022000c90007026b0265022300c900c4009c008f00770008026f026402360230022301e801b000710008026f0268024102370231006800540007026f0265022a01f6019f00530006026902650239022e0226010c00530007026e0264023d023b00840053004e000702680265024002210104010100bc009b004d0009026e0268024802370235022a0148012200480009026e0264023d0239023600e000ca00440008026f026c023602350176010900d100bd00620044000a026c024d0248023b01e101e000fa00d700c40041000a026c02650264024800360005026e026702360226021d00260006025e022e022a011e00f400b6007e003600340022000a026c023d022e01f001da007e002a00160008026e026b02480227021d01f100ad002a0006000902650264025e0231022c003e00050007026b026902680264022b0084002200000008
def p22_10 : List (List ℕ) := unbox8 21 0x26f026e0265023b023a023302320007026f026b023902350231022c022302200008026f0264022602250222021e0006026f02640230022a02240220021c0007023b023402230222021f021c01e601e10008026e026502640234022401130006026e02690234021f01080005026e025502340230022101e201030007026e026402270226022500e20006026e0236022f022b021e01d7012500d50008026b026502230222022001ec00c5000702690230022f022501d900f400c40007026002310229022401d6011e0116010800ce00bc000a0265026402550234022d0106005900070265023e022a0225021c010300520007026f023e023b022b01f1013c00470007026b025c023e0239022e010200b8004100080264022f01e101d800fe00c800be00400008026502640228022101f101ea00ce002e000802350222021f01e4011400c400bc002e0008026e02650223021c00b600280006
def pack22 : List (List (List ℕ)) := [p22_0, p22_1, p22_2, p22_3, p22_4, p22_5, p22_6, p22_7, p22_8, p22_9, p22_10]
theorem length22 : pack22.length = reps2.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def bundle : Slim.Kit.Bundle := fun a b =>
  match a, b with
  | 4,3 => pack43
  | 4,2 => pack42
  | 4,1 => pack41
  | 3,3 => pack33
  | 3,2 => pack32
  | 2,2 => pack22
  | _,_ => []
theorem pair32 : bundle 3 2 = pack32 := rfl

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_10 : part kit data 3 0 0 [9, 18, 96, 132] (win p43_0 0 10) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[9, 18, 96, 132]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=10) (by decide +kernel) block4300_0_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[9, 18, 96, 132]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_11 : part kit data 3 0 0 [9, 48, 66, 132] (win p43_1 0 11) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[9, 48, 66, 132]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=11) (by decide +kernel) block4300_1_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[9, 48, 66, 132]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_11 : part kit data 3 0 0 [9, 48, 66, 260] (win p43_2 0 11) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[9, 48, 66, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=11) (by decide +kernel) block4300_2_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[9, 48, 66, 260]] by decide +kernel]
  exact head4300_2
theorem block4300_3_0_10 : part kit data 3 0 0 [9, 66, 144, 260] (win p43_3 0 10) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_3 : [[9, 66, 144, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_3) (n:=10) (by decide +kernel) block4300_3_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 3 1 = [[9, 66, 144, 260]] by decide +kernel]
  exact head4300_3
theorem block4300_4_0_9 : part kit data 3 0 0 [9, 96, 144, 258] (win p43_4 0 9) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_4 : [[9, 96, 144, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_4) (n:=9) (by decide +kernel) block4300_4_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 4 1 = [[9, 96, 144, 258]] by decide +kernel]
  exact head4300_4
theorem block4300_5_0_11 : part kit data 3 0 0 [24, 65, 130, 260] (win p43_5 0 11) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_5 : [[24, 65, 130, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_5) (n:=11) (by decide +kernel) block4300_5_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 5 1 = [[24, 65, 130, 260]] by decide +kernel]
  exact head4300_5
theorem block4300_6_0_11 : part kit data 3 0 0 [24, 96, 129, 258] (win p43_6 0 11) 19239260838083241802870625048898248928261591440656956380834127638791856333738872368854622194768025215237611323391 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_6 : [[24, 96, 129, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_6) (n:=11) (by decide +kernel) block4300_6_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 6 1 = [[24, 96, 129, 258]] by decide +kernel]
  exact head4300_6
theorem book4300Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4300_1Unit head4300_2Unit
theorem book4300Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4300_0Unit book4300Join_1_3
theorem book4300Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4300_3Unit head4300_4Unit
theorem book4300Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4300_5Unit head4300_6Unit
theorem book4300Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4300Join_3_5 book4300Join_5_7
theorem book4300Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4300Join_0_3 book4300Join_3_7
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=7) (by decide +kernel) book4300Join_0_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_14 : part kit data 2 1 0 [9, 18, 96, 132] (win p42_0 0 14) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[9, 18, 96, 132]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=14) (by decide +kernel) block4210_0_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[9, 18, 96, 132]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_13 : part kit data 2 1 0 [9, 48, 66, 132] (win p42_1 0 13) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[9, 48, 66, 132]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=13) (by decide +kernel) block4210_1_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[9, 48, 66, 132]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_10 : part kit data 2 1 0 [9, 48, 66, 260] (win p42_2 0 10) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[9, 48, 66, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=10) (by decide +kernel) block4210_2_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[9, 48, 66, 260]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_12 : part kit data 2 1 0 [9, 66, 144, 260] (win p42_3 0 12) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[9, 66, 144, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=12) (by decide +kernel) block4210_3_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[9, 66, 144, 260]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_14 : part kit data 2 1 0 [9, 96, 144, 258] (win p42_4 0 14) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[9, 96, 144, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=14) (by decide +kernel) block4210_4_0_14) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[9, 96, 144, 258]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_13 : part kit data 2 1 0 [24, 65, 130, 260] (win p42_5 0 13) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[24, 65, 130, 260]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=13) (by decide +kernel) block4210_5_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[24, 65, 130, 260]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_13 : part kit data 2 1 0 [24, 96, 129, 258] (win p42_6 0 13) 374144419156711147060143317175368453031918731001855 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[24, 96, 129, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=13) (by decide +kernel) block4210_6_0_13) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[24, 96, 129, 258]] by decide +kernel]
  exact head4210_6
theorem book4210Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4210_1Unit head4210_2Unit
theorem book4210Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4210_0Unit book4210Join_1_3
theorem book4210Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4210_3Unit head4210_4Unit
theorem book4210Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4210_5Unit head4210_6Unit
theorem book4210Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4210Join_3_5 book4210Join_5_7
theorem book4210Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4210Join_0_3 book4210Join_3_7
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=7) (by decide +kernel) book4210Join_0_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_5 : part kit data 1 1 1 [9, 18, 96, 132] (win p41_0 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[9, 18, 96, 132]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=5) (by decide +kernel) block4111_0_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[9, 18, 96, 132]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_5 : part kit data 1 1 1 [9, 48, 66, 132] (win p41_1 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[9, 48, 66, 132]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=5) (by decide +kernel) block4111_1_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[9, 48, 66, 132]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_4 : part kit data 1 1 1 [9, 48, 66, 260] (win p41_2 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[9, 48, 66, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=4) (by decide +kernel) block4111_2_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[9, 48, 66, 260]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_5 : part kit data 1 1 1 [9, 66, 144, 260] (win p41_3 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[9, 66, 144, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=5) (by decide +kernel) block4111_3_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[9, 66, 144, 260]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_5 : part kit data 1 1 1 [9, 96, 144, 258] (win p41_4 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[9, 96, 144, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=5) (by decide +kernel) block4111_4_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[9, 96, 144, 258]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_5 : part kit data 1 1 1 [24, 65, 130, 260] (win p41_5 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[24, 65, 130, 260]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=5) (by decide +kernel) block4111_5_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[24, 65, 130, 260]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_4 : part kit data 1 1 1 [24, 96, 129, 258] (win p41_6 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[24, 96, 129, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=4) (by decide +kernel) block4111_6_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[24, 96, 129, 258]] by decide +kernel]
  exact head4111_6
theorem book4111Join_1_3 : (win reps4 1 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=1) (n:=1) (m:=1) head4111_1Unit head4111_2Unit
theorem book4111Join_0_3 : (win reps4 0 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=2) head4111_0Unit book4111Join_1_3
theorem book4111Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4111_3Unit head4111_4Unit
theorem book4111Join_5_7 : (win reps4 5 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=5) (n:=1) (m:=1) head4111_5Unit head4111_6Unit
theorem book4111Join_3_7 : (win reps4 3 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=2) (m:=2) book4111Join_3_5 book4111Join_5_7
theorem book4111Join_0_7 : (win reps4 0 7).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=3) (m:=4) book4111Join_0_3 book4111Join_3_7
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=7) (by decide +kernel) book4111Join_0_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y0
