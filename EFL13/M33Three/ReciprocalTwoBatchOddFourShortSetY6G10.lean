module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY6G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
@[expose] public section
set_option Elab.async false

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_350_405 : Memo.valid (kit.bits 2) 350 (win data2 350 55) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_405_412 : Memo.valid (kit.bits 2) 405 (win data2 405 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_412_545 : Memo.valid (kit.bits 2) 412 (win data2 412 133) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_545_552 : Memo.valid (kit.bits 2) 545 (win data2 545 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_552_559 : Memo.valid (kit.bits 2) 552 (win data2 552 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_559_566 : Memo.valid (kit.bits 2) 559 (win data2 559 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_566_573 : Memo.valid (kit.bits 2) 566 (win data2 566 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_573_580 : Memo.valid (kit.bits 2) 573 (win data2 573 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_580_587 : Memo.valid (kit.bits 2) 580 (win data2 580 7) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_587_595 : Memo.valid (kit.bits 2) 587 (win data2 587 8) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_595_606 : Memo.valid (kit.bits 2) 595 (win data2 595 11) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_606_622 : Memo.valid (kit.bits 2) 606 (win data2 606 16) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 622 := by decide +kernel
theorem fact2Join_7_21 : Memo.valid (kit.bits 2) 7 (win data2 7 14) = true :=
  splitFact (i:=7) (n:=7) (m:=7) fact2_7_14 fact2_14_21 (by rw [fact2Length]; decide)
theorem fact2Join_0_21 : Memo.valid (kit.bits 2) 0 (win data2 0 21) = true :=
  splitFact (i:=0) (n:=7) (m:=14) fact2_0_7 fact2Join_7_21 (by rw [fact2Length]; decide)
theorem fact2Join_28_42 : Memo.valid (kit.bits 2) 28 (win data2 28 14) = true :=
  splitFact (i:=28) (n:=7) (m:=7) fact2_28_35 fact2_35_42 (by rw [fact2Length]; decide)
theorem fact2Join_21_42 : Memo.valid (kit.bits 2) 21 (win data2 21 21) = true :=
  splitFact (i:=21) (n:=7) (m:=14) fact2_21_28 fact2Join_28_42 (by rw [fact2Length]; decide)
theorem fact2Join_0_42 : Memo.valid (kit.bits 2) 0 (win data2 0 42) = true :=
  splitFact (i:=0) (n:=21) (m:=21) fact2Join_0_21 fact2Join_21_42 (by rw [fact2Length]; decide)
theorem fact2Join_49_63 : Memo.valid (kit.bits 2) 49 (win data2 49 14) = true :=
  splitFact (i:=49) (n:=7) (m:=7) fact2_49_56 fact2_56_63 (by rw [fact2Length]; decide)
theorem fact2Join_42_63 : Memo.valid (kit.bits 2) 42 (win data2 42 21) = true :=
  splitFact (i:=42) (n:=7) (m:=14) fact2_42_49 fact2Join_49_63 (by rw [fact2Length]; decide)
theorem fact2Join_63_77 : Memo.valid (kit.bits 2) 63 (win data2 63 14) = true :=
  splitFact (i:=63) (n:=7) (m:=7) fact2_63_70 fact2_70_77 (by rw [fact2Length]; decide)
theorem fact2Join_77_91 : Memo.valid (kit.bits 2) 77 (win data2 77 14) = true :=
  splitFact (i:=77) (n:=7) (m:=7) fact2_77_84 fact2_84_91 (by rw [fact2Length]; decide)
theorem fact2Join_63_91 : Memo.valid (kit.bits 2) 63 (win data2 63 28) = true :=
  splitFact (i:=63) (n:=14) (m:=14) fact2Join_63_77 fact2Join_77_91 (by rw [fact2Length]; decide)
theorem fact2Join_42_91 : Memo.valid (kit.bits 2) 42 (win data2 42 49) = true :=
  splitFact (i:=42) (n:=21) (m:=28) fact2Join_42_63 fact2Join_63_91 (by rw [fact2Length]; decide)
theorem fact2Join_0_91 : Memo.valid (kit.bits 2) 0 (win data2 0 91) = true :=
  splitFact (i:=0) (n:=42) (m:=49) fact2Join_0_42 fact2Join_42_91 (by rw [fact2Length]; decide)
theorem fact2Join_98_112 : Memo.valid (kit.bits 2) 98 (win data2 98 14) = true :=
  splitFact (i:=98) (n:=7) (m:=7) fact2_98_105 fact2_105_112 (by rw [fact2Length]; decide)
theorem fact2Join_91_112 : Memo.valid (kit.bits 2) 91 (win data2 91 21) = true :=
  splitFact (i:=91) (n:=7) (m:=14) fact2_91_98 fact2Join_98_112 (by rw [fact2Length]; decide)
theorem fact2Join_119_133 : Memo.valid (kit.bits 2) 119 (win data2 119 14) = true :=
  splitFact (i:=119) (n:=7) (m:=7) fact2_119_126 fact2_126_133 (by rw [fact2Length]; decide)
theorem fact2Join_112_133 : Memo.valid (kit.bits 2) 112 (win data2 112 21) = true :=
  splitFact (i:=112) (n:=7) (m:=14) fact2_112_119 fact2Join_119_133 (by rw [fact2Length]; decide)
theorem fact2Join_91_133 : Memo.valid (kit.bits 2) 91 (win data2 91 42) = true :=
  splitFact (i:=91) (n:=21) (m:=21) fact2Join_91_112 fact2Join_112_133 (by rw [fact2Length]; decide)
theorem fact2Join_140_154 : Memo.valid (kit.bits 2) 140 (win data2 140 14) = true :=
  splitFact (i:=140) (n:=7) (m:=7) fact2_140_147 fact2_147_154 (by rw [fact2Length]; decide)
theorem fact2Join_133_154 : Memo.valid (kit.bits 2) 133 (win data2 133 21) = true :=
  splitFact (i:=133) (n:=7) (m:=14) fact2_133_140 fact2Join_140_154 (by rw [fact2Length]; decide)
theorem fact2Join_154_168 : Memo.valid (kit.bits 2) 154 (win data2 154 14) = true :=
  splitFact (i:=154) (n:=7) (m:=7) fact2_154_161 fact2_161_168 (by rw [fact2Length]; decide)
theorem fact2Join_168_182 : Memo.valid (kit.bits 2) 168 (win data2 168 14) = true :=
  splitFact (i:=168) (n:=7) (m:=7) fact2_168_175 fact2_175_182 (by rw [fact2Length]; decide)
theorem fact2Join_154_182 : Memo.valid (kit.bits 2) 154 (win data2 154 28) = true :=
  splitFact (i:=154) (n:=14) (m:=14) fact2Join_154_168 fact2Join_168_182 (by rw [fact2Length]; decide)
theorem fact2Join_133_182 : Memo.valid (kit.bits 2) 133 (win data2 133 49) = true :=
  splitFact (i:=133) (n:=21) (m:=28) fact2Join_133_154 fact2Join_154_182 (by rw [fact2Length]; decide)
theorem fact2Join_91_182 : Memo.valid (kit.bits 2) 91 (win data2 91 91) = true :=
  splitFact (i:=91) (n:=42) (m:=49) fact2Join_91_133 fact2Join_133_182 (by rw [fact2Length]; decide)
theorem fact2Join_0_182 : Memo.valid (kit.bits 2) 0 (win data2 0 182) = true :=
  splitFact (i:=0) (n:=91) (m:=91) fact2Join_0_91 fact2Join_91_182 (by rw [fact2Length]; decide)
theorem fact2Join_189_203 : Memo.valid (kit.bits 2) 189 (win data2 189 14) = true :=
  splitFact (i:=189) (n:=7) (m:=7) fact2_189_196 fact2_196_203 (by rw [fact2Length]; decide)
theorem fact2Join_182_203 : Memo.valid (kit.bits 2) 182 (win data2 182 21) = true :=
  splitFact (i:=182) (n:=7) (m:=14) fact2_182_189 fact2Join_189_203 (by rw [fact2Length]; decide)
theorem fact2Join_211_225 : Memo.valid (kit.bits 2) 211 (win data2 211 14) = true :=
  splitFact (i:=211) (n:=7) (m:=7) fact2_211_218 fact2_218_225 (by rw [fact2Length]; decide)
theorem fact2Join_203_225 : Memo.valid (kit.bits 2) 203 (win data2 203 22) = true :=
  splitFact (i:=203) (n:=8) (m:=14) fact2_203_211 fact2Join_211_225 (by rw [fact2Length]; decide)
theorem fact2Join_182_225 : Memo.valid (kit.bits 2) 182 (win data2 182 43) = true :=
  splitFact (i:=182) (n:=21) (m:=22) fact2Join_182_203 fact2Join_203_225 (by rw [fact2Length]; decide)
theorem fact2Join_232_250 : Memo.valid (kit.bits 2) 232 (win data2 232 18) = true :=
  splitFact (i:=232) (n:=7) (m:=11) fact2_232_239 fact2_239_250 (by rw [fact2Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Join_225_250 : Memo.valid (kit.bits 2) 225 (win data2 225 25) = true :=
  splitFact (i:=225) (n:=7) (m:=18) fact2_225_232 fact2Join_232_250 (by rw [fact2Length]; decide)
theorem fact2Join_250_295 : Memo.valid (kit.bits 2) 250 (win data2 250 45) = true :=
  splitFact (i:=250) (n:=15) (m:=30) fact2_250_265 fact2_265_295 (by rw [fact2Length]; decide)
theorem fact2Join_295_343 : Memo.valid (kit.bits 2) 295 (win data2 295 48) = true :=
  splitFact (i:=295) (n:=41) (m:=7) fact2_295_336 fact2_336_343 (by rw [fact2Length]; decide)
theorem fact2Join_250_343 : Memo.valid (kit.bits 2) 250 (win data2 250 93) = true :=
  splitFact (i:=250) (n:=45) (m:=48) fact2Join_250_295 fact2Join_295_343 (by rw [fact2Length]; decide)
theorem fact2Join_225_343 : Memo.valid (kit.bits 2) 225 (win data2 225 118) = true :=
  splitFact (i:=225) (n:=25) (m:=93) fact2Join_225_250 fact2Join_250_343 (by rw [fact2Length]; decide)
theorem fact2Join_182_343 : Memo.valid (kit.bits 2) 182 (win data2 182 161) = true :=
  splitFact (i:=182) (n:=43) (m:=118) fact2Join_182_225 fact2Join_225_343 (by rw [fact2Length]; decide)
theorem fact2Join_350_412 : Memo.valid (kit.bits 2) 350 (win data2 350 62) = true :=
  splitFact (i:=350) (n:=55) (m:=7) fact2_350_405 fact2_405_412 (by rw [fact2Length]; decide)
theorem fact2Join_343_412 : Memo.valid (kit.bits 2) 343 (win data2 343 69) = true :=
  splitFact (i:=343) (n:=7) (m:=62) fact2_343_350 fact2Join_350_412 (by rw [fact2Length]; decide)
theorem fact2Join_545_559 : Memo.valid (kit.bits 2) 545 (win data2 545 14) = true :=
  splitFact (i:=545) (n:=7) (m:=7) fact2_545_552 fact2_552_559 (by rw [fact2Length]; decide)
theorem fact2Join_412_559 : Memo.valid (kit.bits 2) 412 (win data2 412 147) = true :=
  splitFact (i:=412) (n:=133) (m:=14) fact2_412_545 fact2Join_545_559 (by rw [fact2Length]; decide)
theorem fact2Join_343_559 : Memo.valid (kit.bits 2) 343 (win data2 343 216) = true :=
  splitFact (i:=343) (n:=69) (m:=147) fact2Join_343_412 fact2Join_412_559 (by rw [fact2Length]; decide)
theorem fact2Join_566_580 : Memo.valid (kit.bits 2) 566 (win data2 566 14) = true :=
  splitFact (i:=566) (n:=7) (m:=7) fact2_566_573 fact2_573_580 (by rw [fact2Length]; decide)
theorem fact2Join_559_580 : Memo.valid (kit.bits 2) 559 (win data2 559 21) = true :=
  splitFact (i:=559) (n:=7) (m:=14) fact2_559_566 fact2Join_566_580 (by rw [fact2Length]; decide)
theorem fact2Join_580_595 : Memo.valid (kit.bits 2) 580 (win data2 580 15) = true :=
  splitFact (i:=580) (n:=7) (m:=8) fact2_580_587 fact2_587_595 (by rw [fact2Length]; decide)
theorem fact2Join_595_622 : Memo.valid (kit.bits 2) 595 (win data2 595 27) = true :=
  splitFact (i:=595) (n:=11) (m:=16) fact2_595_606 fact2_606_622 (by rw [fact2Length]; decide)
theorem fact2Join_580_622 : Memo.valid (kit.bits 2) 580 (win data2 580 42) = true :=
  splitFact (i:=580) (n:=15) (m:=27) fact2Join_580_595 fact2Join_595_622 (by rw [fact2Length]; decide)
theorem fact2Join_559_622 : Memo.valid (kit.bits 2) 559 (win data2 559 63) = true :=
  splitFact (i:=559) (n:=21) (m:=42) fact2Join_559_580 fact2Join_580_622 (by rw [fact2Length]; decide)
theorem fact2Join_343_622 : Memo.valid (kit.bits 2) 343 (win data2 343 279) = true :=
  splitFact (i:=343) (n:=216) (m:=63) fact2Join_343_559 fact2Join_559_622 (by rw [fact2Length]; decide)
theorem fact2Join_182_622 : Memo.valid (kit.bits 2) 182 (win data2 182 440) = true :=
  splitFact (i:=182) (n:=161) (m:=279) fact2Join_182_343 fact2Join_343_622 (by rw [fact2Length]; decide)
theorem fact2Join_0_622 : Memo.valid (kit.bits 2) 0 (win data2 0 622) = true :=
  splitFact (i:=0) (n:=182) (m:=440) fact2Join_0_182 fact2Join_182_622 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_622

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_3 : Memo.valid (kit.bits 3) 0 (win data3 0 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_3_8 : Memo.valid (kit.bits 3) 3 (win data3 3 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_8_12 : Memo.valid (kit.bits 3) 8 (win data3 8 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_12_16 : Memo.valid (kit.bits 3) 12 (win data3 12 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_16_19 : Memo.valid (kit.bits 3) 16 (win data3 16 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_19_22 : Memo.valid (kit.bits 3) 19 (win data3 19 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_22_26 : Memo.valid (kit.bits 3) 22 (win data3 22 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_26_31 : Memo.valid (kit.bits 3) 26 (win data3 26 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_31_34 : Memo.valid (kit.bits 3) 31 (win data3 31 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_34_37 : Memo.valid (kit.bits 3) 34 (win data3 34 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_37_40 : Memo.valid (kit.bits 3) 37 (win data3 37 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_40_43 : Memo.valid (kit.bits 3) 40 (win data3 40 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_43_46 : Memo.valid (kit.bits 3) 43 (win data3 43 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_46_51 : Memo.valid (kit.bits 3) 46 (win data3 46 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_51_54 : Memo.valid (kit.bits 3) 51 (win data3 51 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_54_58 : Memo.valid (kit.bits 3) 54 (win data3 54 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_58_61 : Memo.valid (kit.bits 3) 58 (win data3 58 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_61_65 : Memo.valid (kit.bits 3) 61 (win data3 61 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_65_70 : Memo.valid (kit.bits 3) 65 (win data3 65 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_70_74 : Memo.valid (kit.bits 3) 70 (win data3 70 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_74_78 : Memo.valid (kit.bits 3) 74 (win data3 74 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_78_81 : Memo.valid (kit.bits 3) 78 (win data3 78 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_81_84 : Memo.valid (kit.bits 3) 81 (win data3 81 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_84_87 : Memo.valid (kit.bits 3) 84 (win data3 84 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_87_90 : Memo.valid (kit.bits 3) 87 (win data3 87 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_90_93 : Memo.valid (kit.bits 3) 90 (win data3 90 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_93_96 : Memo.valid (kit.bits 3) 93 (win data3 93 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_96_99 : Memo.valid (kit.bits 3) 96 (win data3 96 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_99_102 : Memo.valid (kit.bits 3) 99 (win data3 99 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_102_108 : Memo.valid (kit.bits 3) 102 (win data3 102 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_108_112 : Memo.valid (kit.bits 3) 108 (win data3 108 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_112_115 : Memo.valid (kit.bits 3) 112 (win data3 112 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_115_118 : Memo.valid (kit.bits 3) 115 (win data3 115 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_118_121 : Memo.valid (kit.bits 3) 118 (win data3 118 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_121_124 : Memo.valid (kit.bits 3) 121 (win data3 121 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_124_128 : Memo.valid (kit.bits 3) 124 (win data3 124 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_128_131 : Memo.valid (kit.bits 3) 128 (win data3 128 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_131_134 : Memo.valid (kit.bits 3) 131 (win data3 131 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_134_137 : Memo.valid (kit.bits 3) 134 (win data3 134 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_137_140 : Memo.valid (kit.bits 3) 137 (win data3 137 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_140_143 : Memo.valid (kit.bits 3) 140 (win data3 140 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_143_148 : Memo.valid (kit.bits 3) 143 (win data3 143 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_148_157 : Memo.valid (kit.bits 3) 148 (win data3 148 9) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_157_161 : Memo.valid (kit.bits 3) 157 (win data3 157 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_161_168 : Memo.valid (kit.bits 3) 161 (win data3 161 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_168_171 : Memo.valid (kit.bits 3) 168 (win data3 168 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_171_177 : Memo.valid (kit.bits 3) 171 (win data3 171 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_177_181 : Memo.valid (kit.bits 3) 177 (win data3 177 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_181_192 : Memo.valid (kit.bits 3) 181 (win data3 181 11) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_192_208 : Memo.valid (kit.bits 3) 192 (win data3 192 16) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_208_214 : Memo.valid (kit.bits 3) 208 (win data3 208 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_214_217 : Memo.valid (kit.bits 3) 214 (win data3 214 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_217_223 : Memo.valid (kit.bits 3) 217 (win data3 217 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_223_226 : Memo.valid (kit.bits 3) 223 (win data3 223 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_226_229 : Memo.valid (kit.bits 3) 226 (win data3 226 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_229_232 : Memo.valid (kit.bits 3) 229 (win data3 229 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_232_235 : Memo.valid (kit.bits 3) 232 (win data3 232 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_235_238 : Memo.valid (kit.bits 3) 235 (win data3 235 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_238_248 : Memo.valid (kit.bits 3) 238 (win data3 238 10) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_248_291 : Memo.valid (kit.bits 3) 248 (win data3 248 43) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_291_337 : Memo.valid (kit.bits 3) 291 (win data3 291 46) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_337_340 : Memo.valid (kit.bits 3) 337 (win data3 337 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_340_343 : Memo.valid (kit.bits 3) 340 (win data3 340 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_343_346 : Memo.valid (kit.bits 3) 343 (win data3 343 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_346_349 : Memo.valid (kit.bits 3) 346 (win data3 346 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_349_400 : Memo.valid (kit.bits 3) 349 (win data3 349 51) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_400_403 : Memo.valid (kit.bits 3) 400 (win data3 400 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_403_406 : Memo.valid (kit.bits 3) 403 (win data3 403 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_406_409 : Memo.valid (kit.bits 3) 406 (win data3 406 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_409_412 : Memo.valid (kit.bits 3) 409 (win data3 409 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_412_415 : Memo.valid (kit.bits 3) 412 (win data3 412 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_415_545 : Memo.valid (kit.bits 3) 415 (win data3 415 130) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_545_549 : Memo.valid (kit.bits 3) 545 (win data3 545 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_549_552 : Memo.valid (kit.bits 3) 549 (win data3 549 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_552_559 : Memo.valid (kit.bits 3) 552 (win data3 552 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_559_562 : Memo.valid (kit.bits 3) 559 (win data3 559 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_562_566 : Memo.valid (kit.bits 3) 562 (win data3 562 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_566_569 : Memo.valid (kit.bits 3) 566 (win data3 566 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_569_572 : Memo.valid (kit.bits 3) 569 (win data3 569 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_572_576 : Memo.valid (kit.bits 3) 572 (win data3 572 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_576_579 : Memo.valid (kit.bits 3) 576 (win data3 576 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_579_582 : Memo.valid (kit.bits 3) 579 (win data3 579 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_582_585 : Memo.valid (kit.bits 3) 582 (win data3 582 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_585_588 : Memo.valid (kit.bits 3) 585 (win data3 585 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_588_591 : Memo.valid (kit.bits 3) 588 (win data3 588 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_591_595 : Memo.valid (kit.bits 3) 591 (win data3 591 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_595_598 : Memo.valid (kit.bits 3) 595 (win data3 595 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_598_602 : Memo.valid (kit.bits 3) 598 (win data3 598 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_602_606 : Memo.valid (kit.bits 3) 602 (win data3 602 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 606 := by decide +kernel
theorem fact3Join_0_8 : Memo.valid (kit.bits 3) 0 (win data3 0 8) = true :=
  splitFact (i:=0) (n:=3) (m:=5) fact3_0_3 fact3_3_8 (by rw [fact3Length]; decide)
theorem fact3Join_12_19 : Memo.valid (kit.bits 3) 12 (win data3 12 7) = true :=
  splitFact (i:=12) (n:=4) (m:=3) fact3_12_16 fact3_16_19 (by rw [fact3Length]; decide)
theorem fact3Join_8_19 : Memo.valid (kit.bits 3) 8 (win data3 8 11) = true :=
  splitFact (i:=8) (n:=4) (m:=7) fact3_8_12 fact3Join_12_19 (by rw [fact3Length]; decide)
theorem fact3Join_0_19 : Memo.valid (kit.bits 3) 0 (win data3 0 19) = true :=
  splitFact (i:=0) (n:=8) (m:=11) fact3Join_0_8 fact3Join_8_19 (by rw [fact3Length]; decide)
theorem fact3Join_22_31 : Memo.valid (kit.bits 3) 22 (win data3 22 9) = true :=
  splitFact (i:=22) (n:=4) (m:=5) fact3_22_26 fact3_26_31 (by rw [fact3Length]; decide)
theorem fact3Join_19_31 : Memo.valid (kit.bits 3) 19 (win data3 19 12) = true :=
  splitFact (i:=19) (n:=3) (m:=9) fact3_19_22 fact3Join_22_31 (by rw [fact3Length]; decide)
theorem fact3Join_34_40 : Memo.valid (kit.bits 3) 34 (win data3 34 6) = true :=
  splitFact (i:=34) (n:=3) (m:=3) fact3_34_37 fact3_37_40 (by rw [fact3Length]; decide)
theorem fact3Join_31_40 : Memo.valid (kit.bits 3) 31 (win data3 31 9) = true :=
  splitFact (i:=31) (n:=3) (m:=6) fact3_31_34 fact3Join_34_40 (by rw [fact3Length]; decide)
theorem fact3Join_19_40 : Memo.valid (kit.bits 3) 19 (win data3 19 21) = true :=
  splitFact (i:=19) (n:=12) (m:=9) fact3Join_19_31 fact3Join_31_40 (by rw [fact3Length]; decide)
theorem fact3Join_0_40 : Memo.valid (kit.bits 3) 0 (win data3 0 40) = true :=
  splitFact (i:=0) (n:=19) (m:=21) fact3Join_0_19 fact3Join_19_40 (by rw [fact3Length]; decide)
theorem fact3Join_40_46 : Memo.valid (kit.bits 3) 40 (win data3 40 6) = true :=
  splitFact (i:=40) (n:=3) (m:=3) fact3_40_43 fact3_43_46 (by rw [fact3Length]; decide)
theorem fact3Join_51_58 : Memo.valid (kit.bits 3) 51 (win data3 51 7) = true :=
  splitFact (i:=51) (n:=3) (m:=4) fact3_51_54 fact3_54_58 (by rw [fact3Length]; decide)
theorem fact3Join_46_58 : Memo.valid (kit.bits 3) 46 (win data3 46 12) = true :=
  splitFact (i:=46) (n:=5) (m:=7) fact3_46_51 fact3Join_51_58 (by rw [fact3Length]; decide)
theorem fact3Join_40_58 : Memo.valid (kit.bits 3) 40 (win data3 40 18) = true :=
  splitFact (i:=40) (n:=6) (m:=12) fact3Join_40_46 fact3Join_46_58 (by rw [fact3Length]; decide)
theorem fact3Join_61_70 : Memo.valid (kit.bits 3) 61 (win data3 61 9) = true :=
  splitFact (i:=61) (n:=4) (m:=5) fact3_61_65 fact3_65_70 (by rw [fact3Length]; decide)
theorem fact3Join_58_70 : Memo.valid (kit.bits 3) 58 (win data3 58 12) = true :=
  splitFact (i:=58) (n:=3) (m:=9) fact3_58_61 fact3Join_61_70 (by rw [fact3Length]; decide)
theorem fact3Join_74_81 : Memo.valid (kit.bits 3) 74 (win data3 74 7) = true :=
  splitFact (i:=74) (n:=4) (m:=3) fact3_74_78 fact3_78_81 (by rw [fact3Length]; decide)
theorem fact3Join_70_81 : Memo.valid (kit.bits 3) 70 (win data3 70 11) = true :=
  splitFact (i:=70) (n:=4) (m:=7) fact3_70_74 fact3Join_74_81 (by rw [fact3Length]; decide)
theorem fact3Join_58_81 : Memo.valid (kit.bits 3) 58 (win data3 58 23) = true :=
  splitFact (i:=58) (n:=12) (m:=11) fact3Join_58_70 fact3Join_70_81 (by rw [fact3Length]; decide)
theorem fact3Join_40_81 : Memo.valid (kit.bits 3) 40 (win data3 40 41) = true :=
  splitFact (i:=40) (n:=18) (m:=23) fact3Join_40_58 fact3Join_58_81 (by rw [fact3Length]; decide)
theorem fact3Join_0_81 : Memo.valid (kit.bits 3) 0 (win data3 0 81) = true :=
  splitFact (i:=0) (n:=40) (m:=41) fact3Join_0_40 fact3Join_40_81 (by rw [fact3Length]; decide)
theorem fact3Join_81_87 : Memo.valid (kit.bits 3) 81 (win data3 81 6) = true :=
  splitFact (i:=81) (n:=3) (m:=3) fact3_81_84 fact3_84_87 (by rw [fact3Length]; decide)
theorem fact3Join_90_96 : Memo.valid (kit.bits 3) 90 (win data3 90 6) = true :=
  splitFact (i:=90) (n:=3) (m:=3) fact3_90_93 fact3_93_96 (by rw [fact3Length]; decide)
theorem fact3Join_87_96 : Memo.valid (kit.bits 3) 87 (win data3 87 9) = true :=
  splitFact (i:=87) (n:=3) (m:=6) fact3_87_90 fact3Join_90_96 (by rw [fact3Length]; decide)
theorem fact3Join_81_96 : Memo.valid (kit.bits 3) 81 (win data3 81 15) = true :=
  splitFact (i:=81) (n:=6) (m:=9) fact3Join_81_87 fact3Join_87_96 (by rw [fact3Length]; decide)
theorem fact3Join_99_108 : Memo.valid (kit.bits 3) 99 (win data3 99 9) = true :=
  splitFact (i:=99) (n:=3) (m:=6) fact3_99_102 fact3_102_108 (by rw [fact3Length]; decide)
theorem fact3Join_96_108 : Memo.valid (kit.bits 3) 96 (win data3 96 12) = true :=
  splitFact (i:=96) (n:=3) (m:=9) fact3_96_99 fact3Join_99_108 (by rw [fact3Length]; decide)
theorem fact3Join_112_118 : Memo.valid (kit.bits 3) 112 (win data3 112 6) = true :=
  splitFact (i:=112) (n:=3) (m:=3) fact3_112_115 fact3_115_118 (by rw [fact3Length]; decide)
theorem fact3Join_108_118 : Memo.valid (kit.bits 3) 108 (win data3 108 10) = true :=
  splitFact (i:=108) (n:=4) (m:=6) fact3_108_112 fact3Join_112_118 (by rw [fact3Length]; decide)
theorem fact3Join_96_118 : Memo.valid (kit.bits 3) 96 (win data3 96 22) = true :=
  splitFact (i:=96) (n:=12) (m:=10) fact3Join_96_108 fact3Join_108_118 (by rw [fact3Length]; decide)
theorem fact3Join_81_118 : Memo.valid (kit.bits 3) 81 (win data3 81 37) = true :=
  splitFact (i:=81) (n:=15) (m:=22) fact3Join_81_96 fact3Join_96_118 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_118_124 : Memo.valid (kit.bits 3) 118 (win data3 118 6) = true :=
  splitFact (i:=118) (n:=3) (m:=3) fact3_118_121 fact3_121_124 (by rw [fact3Length]; decide)
theorem fact3Join_128_134 : Memo.valid (kit.bits 3) 128 (win data3 128 6) = true :=
  splitFact (i:=128) (n:=3) (m:=3) fact3_128_131 fact3_131_134 (by rw [fact3Length]; decide)
theorem fact3Join_124_134 : Memo.valid (kit.bits 3) 124 (win data3 124 10) = true :=
  splitFact (i:=124) (n:=4) (m:=6) fact3_124_128 fact3Join_128_134 (by rw [fact3Length]; decide)
theorem fact3Join_118_134 : Memo.valid (kit.bits 3) 118 (win data3 118 16) = true :=
  splitFact (i:=118) (n:=6) (m:=10) fact3Join_118_124 fact3Join_124_134 (by rw [fact3Length]; decide)
theorem fact3Join_137_143 : Memo.valid (kit.bits 3) 137 (win data3 137 6) = true :=
  splitFact (i:=137) (n:=3) (m:=3) fact3_137_140 fact3_140_143 (by rw [fact3Length]; decide)
theorem fact3Join_134_143 : Memo.valid (kit.bits 3) 134 (win data3 134 9) = true :=
  splitFact (i:=134) (n:=3) (m:=6) fact3_134_137 fact3Join_137_143 (by rw [fact3Length]; decide)
theorem fact3Join_148_161 : Memo.valid (kit.bits 3) 148 (win data3 148 13) = true :=
  splitFact (i:=148) (n:=9) (m:=4) fact3_148_157 fact3_157_161 (by rw [fact3Length]; decide)
theorem fact3Join_143_161 : Memo.valid (kit.bits 3) 143 (win data3 143 18) = true :=
  splitFact (i:=143) (n:=5) (m:=13) fact3_143_148 fact3Join_148_161 (by rw [fact3Length]; decide)
theorem fact3Join_134_161 : Memo.valid (kit.bits 3) 134 (win data3 134 27) = true :=
  splitFact (i:=134) (n:=9) (m:=18) fact3Join_134_143 fact3Join_143_161 (by rw [fact3Length]; decide)
theorem fact3Join_118_161 : Memo.valid (kit.bits 3) 118 (win data3 118 43) = true :=
  splitFact (i:=118) (n:=16) (m:=27) fact3Join_118_134 fact3Join_134_161 (by rw [fact3Length]; decide)
theorem fact3Join_81_161 : Memo.valid (kit.bits 3) 81 (win data3 81 80) = true :=
  splitFact (i:=81) (n:=37) (m:=43) fact3Join_81_118 fact3Join_118_161 (by rw [fact3Length]; decide)
theorem fact3Join_0_161 : Memo.valid (kit.bits 3) 0 (win data3 0 161) = true :=
  splitFact (i:=0) (n:=81) (m:=80) fact3Join_0_81 fact3Join_81_161 (by rw [fact3Length]; decide)
theorem fact3Join_161_171 : Memo.valid (kit.bits 3) 161 (win data3 161 10) = true :=
  splitFact (i:=161) (n:=7) (m:=3) fact3_161_168 fact3_168_171 (by rw [fact3Length]; decide)
theorem fact3Join_177_192 : Memo.valid (kit.bits 3) 177 (win data3 177 15) = true :=
  splitFact (i:=177) (n:=4) (m:=11) fact3_177_181 fact3_181_192 (by rw [fact3Length]; decide)
theorem fact3Join_171_192 : Memo.valid (kit.bits 3) 171 (win data3 171 21) = true :=
  splitFact (i:=171) (n:=6) (m:=15) fact3_171_177 fact3Join_177_192 (by rw [fact3Length]; decide)
theorem fact3Join_161_192 : Memo.valid (kit.bits 3) 161 (win data3 161 31) = true :=
  splitFact (i:=161) (n:=10) (m:=21) fact3Join_161_171 fact3Join_171_192 (by rw [fact3Length]; decide)
theorem fact3Join_208_217 : Memo.valid (kit.bits 3) 208 (win data3 208 9) = true :=
  splitFact (i:=208) (n:=6) (m:=3) fact3_208_214 fact3_214_217 (by rw [fact3Length]; decide)
theorem fact3Join_192_217 : Memo.valid (kit.bits 3) 192 (win data3 192 25) = true :=
  splitFact (i:=192) (n:=16) (m:=9) fact3_192_208 fact3Join_208_217 (by rw [fact3Length]; decide)
theorem fact3Join_223_229 : Memo.valid (kit.bits 3) 223 (win data3 223 6) = true :=
  splitFact (i:=223) (n:=3) (m:=3) fact3_223_226 fact3_226_229 (by rw [fact3Length]; decide)
theorem fact3Join_217_229 : Memo.valid (kit.bits 3) 217 (win data3 217 12) = true :=
  splitFact (i:=217) (n:=6) (m:=6) fact3_217_223 fact3Join_223_229 (by rw [fact3Length]; decide)
theorem fact3Join_192_229 : Memo.valid (kit.bits 3) 192 (win data3 192 37) = true :=
  splitFact (i:=192) (n:=25) (m:=12) fact3Join_192_217 fact3Join_217_229 (by rw [fact3Length]; decide)
theorem fact3Join_161_229 : Memo.valid (kit.bits 3) 161 (win data3 161 68) = true :=
  splitFact (i:=161) (n:=31) (m:=37) fact3Join_161_192 fact3Join_192_229 (by rw [fact3Length]; decide)
theorem fact3Join_229_235 : Memo.valid (kit.bits 3) 229 (win data3 229 6) = true :=
  splitFact (i:=229) (n:=3) (m:=3) fact3_229_232 fact3_232_235 (by rw [fact3Length]; decide)
theorem fact3Join_238_291 : Memo.valid (kit.bits 3) 238 (win data3 238 53) = true :=
  splitFact (i:=238) (n:=10) (m:=43) fact3_238_248 fact3_248_291 (by rw [fact3Length]; decide)
theorem fact3Join_235_291 : Memo.valid (kit.bits 3) 235 (win data3 235 56) = true :=
  splitFact (i:=235) (n:=3) (m:=53) fact3_235_238 fact3Join_238_291 (by rw [fact3Length]; decide)
theorem fact3Join_229_291 : Memo.valid (kit.bits 3) 229 (win data3 229 62) = true :=
  splitFact (i:=229) (n:=6) (m:=56) fact3Join_229_235 fact3Join_235_291 (by rw [fact3Length]; decide)
theorem fact3Join_337_343 : Memo.valid (kit.bits 3) 337 (win data3 337 6) = true :=
  splitFact (i:=337) (n:=3) (m:=3) fact3_337_340 fact3_340_343 (by rw [fact3Length]; decide)
theorem fact3Join_291_343 : Memo.valid (kit.bits 3) 291 (win data3 291 52) = true :=
  splitFact (i:=291) (n:=46) (m:=6) fact3_291_337 fact3Join_337_343 (by rw [fact3Length]; decide)
theorem fact3Join_346_400 : Memo.valid (kit.bits 3) 346 (win data3 346 54) = true :=
  splitFact (i:=346) (n:=3) (m:=51) fact3_346_349 fact3_349_400 (by rw [fact3Length]; decide)
theorem fact3Join_343_400 : Memo.valid (kit.bits 3) 343 (win data3 343 57) = true :=
  splitFact (i:=343) (n:=3) (m:=54) fact3_343_346 fact3Join_346_400 (by rw [fact3Length]; decide)
theorem fact3Join_291_400 : Memo.valid (kit.bits 3) 291 (win data3 291 109) = true :=
  splitFact (i:=291) (n:=52) (m:=57) fact3Join_291_343 fact3Join_343_400 (by rw [fact3Length]; decide)
theorem fact3Join_229_400 : Memo.valid (kit.bits 3) 229 (win data3 229 171) = true :=
  splitFact (i:=229) (n:=62) (m:=109) fact3Join_229_291 fact3Join_291_400 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_161_400 : Memo.valid (kit.bits 3) 161 (win data3 161 239) = true :=
  splitFact (i:=161) (n:=68) (m:=171) fact3Join_161_229 fact3Join_229_400 (by rw [fact3Length]; decide)
theorem fact3Join_400_406 : Memo.valid (kit.bits 3) 400 (win data3 400 6) = true :=
  splitFact (i:=400) (n:=3) (m:=3) fact3_400_403 fact3_403_406 (by rw [fact3Length]; decide)
theorem fact3Join_409_415 : Memo.valid (kit.bits 3) 409 (win data3 409 6) = true :=
  splitFact (i:=409) (n:=3) (m:=3) fact3_409_412 fact3_412_415 (by rw [fact3Length]; decide)
theorem fact3Join_406_415 : Memo.valid (kit.bits 3) 406 (win data3 406 9) = true :=
  splitFact (i:=406) (n:=3) (m:=6) fact3_406_409 fact3Join_409_415 (by rw [fact3Length]; decide)
theorem fact3Join_400_415 : Memo.valid (kit.bits 3) 400 (win data3 400 15) = true :=
  splitFact (i:=400) (n:=6) (m:=9) fact3Join_400_406 fact3Join_406_415 (by rw [fact3Length]; decide)
theorem fact3Join_545_552 : Memo.valid (kit.bits 3) 545 (win data3 545 7) = true :=
  splitFact (i:=545) (n:=4) (m:=3) fact3_545_549 fact3_549_552 (by rw [fact3Length]; decide)
theorem fact3Join_415_552 : Memo.valid (kit.bits 3) 415 (win data3 415 137) = true :=
  splitFact (i:=415) (n:=130) (m:=7) fact3_415_545 fact3Join_545_552 (by rw [fact3Length]; decide)
theorem fact3Join_559_566 : Memo.valid (kit.bits 3) 559 (win data3 559 7) = true :=
  splitFact (i:=559) (n:=3) (m:=4) fact3_559_562 fact3_562_566 (by rw [fact3Length]; decide)
theorem fact3Join_552_566 : Memo.valid (kit.bits 3) 552 (win data3 552 14) = true :=
  splitFact (i:=552) (n:=7) (m:=7) fact3_552_559 fact3Join_559_566 (by rw [fact3Length]; decide)
theorem fact3Join_415_566 : Memo.valid (kit.bits 3) 415 (win data3 415 151) = true :=
  splitFact (i:=415) (n:=137) (m:=14) fact3Join_415_552 fact3Join_552_566 (by rw [fact3Length]; decide)
theorem fact3Join_400_566 : Memo.valid (kit.bits 3) 400 (win data3 400 166) = true :=
  splitFact (i:=400) (n:=15) (m:=151) fact3Join_400_415 fact3Join_415_566 (by rw [fact3Length]; decide)
theorem fact3Join_569_576 : Memo.valid (kit.bits 3) 569 (win data3 569 7) = true :=
  splitFact (i:=569) (n:=3) (m:=4) fact3_569_572 fact3_572_576 (by rw [fact3Length]; decide)
theorem fact3Join_566_576 : Memo.valid (kit.bits 3) 566 (win data3 566 10) = true :=
  splitFact (i:=566) (n:=3) (m:=7) fact3_566_569 fact3Join_569_576 (by rw [fact3Length]; decide)
theorem fact3Join_579_585 : Memo.valid (kit.bits 3) 579 (win data3 579 6) = true :=
  splitFact (i:=579) (n:=3) (m:=3) fact3_579_582 fact3_582_585 (by rw [fact3Length]; decide)
theorem fact3Join_576_585 : Memo.valid (kit.bits 3) 576 (win data3 576 9) = true :=
  splitFact (i:=576) (n:=3) (m:=6) fact3_576_579 fact3Join_579_585 (by rw [fact3Length]; decide)
theorem fact3Join_566_585 : Memo.valid (kit.bits 3) 566 (win data3 566 19) = true :=
  splitFact (i:=566) (n:=10) (m:=9) fact3Join_566_576 fact3Join_576_585 (by rw [fact3Length]; decide)
theorem fact3Join_588_595 : Memo.valid (kit.bits 3) 588 (win data3 588 7) = true :=
  splitFact (i:=588) (n:=3) (m:=4) fact3_588_591 fact3_591_595 (by rw [fact3Length]; decide)
theorem fact3Join_585_595 : Memo.valid (kit.bits 3) 585 (win data3 585 10) = true :=
  splitFact (i:=585) (n:=3) (m:=7) fact3_585_588 fact3Join_588_595 (by rw [fact3Length]; decide)
theorem fact3Join_598_606 : Memo.valid (kit.bits 3) 598 (win data3 598 8) = true :=
  splitFact (i:=598) (n:=4) (m:=4) fact3_598_602 fact3_602_606 (by rw [fact3Length]; decide)
theorem fact3Join_595_606 : Memo.valid (kit.bits 3) 595 (win data3 595 11) = true :=
  splitFact (i:=595) (n:=3) (m:=8) fact3_595_598 fact3Join_598_606 (by rw [fact3Length]; decide)
theorem fact3Join_585_606 : Memo.valid (kit.bits 3) 585 (win data3 585 21) = true :=
  splitFact (i:=585) (n:=10) (m:=11) fact3Join_585_595 fact3Join_595_606 (by rw [fact3Length]; decide)
theorem fact3Join_566_606 : Memo.valid (kit.bits 3) 566 (win data3 566 40) = true :=
  splitFact (i:=566) (n:=19) (m:=21) fact3Join_566_585 fact3Join_585_606 (by rw [fact3Length]; decide)
theorem fact3Join_400_606 : Memo.valid (kit.bits 3) 400 (win data3 400 206) = true :=
  splitFact (i:=400) (n:=166) (m:=40) fact3Join_400_566 fact3Join_566_606 (by rw [fact3Length]; decide)
theorem fact3Join_161_606 : Memo.valid (kit.bits 3) 161 (win data3 161 445) = true :=
  splitFact (i:=161) (n:=239) (m:=206) fact3Join_161_400 fact3Join_400_606 (by rw [fact3Length]; decide)
theorem fact3Join_0_606 : Memo.valid (kit.bits 3) 0 (win data3 0 606) = true :=
  splitFact (i:=0) (n:=161) (m:=445) fact3Join_0_161 fact3Join_161_606 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_606

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

namespace EflAux0296
def unroll8 : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % 65536) :: unroll8 n (z >>> 16)

def unbox8 : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, z =>
    let h := z % 65536
    unroll8 h (z >>> 16) :: unbox8 n (z >>> (16 * (h+1)))

end EflAux0296
open EflAux0296 (unroll8 unbox8)
def p43_0 : List (List ℕ) := unbox8 10 0x72000101590001024500010151000100e800010079000100a800010011000100590001002d0001
def p43_1 : List (List ℕ) := unbox8 9 0xea0001024b000100ef0001015c0001012c000102490001008900010050000100110001
def p43_2 : List (List ℕ) := unbox8 9 0x8900010244000100830001008e0001008500010087000100e60001002b000100e30001
def p43_3 : List (List ℕ) := unbox8 10 0x2b00010007000100d0000100a50001008400010020000100150001008f0001007c000100360001
def p43_4 : List (List ℕ) := unbox8 9 0x198000101960001002c000100020001002600010028000100200001015c0001000c0001
def p43_5 : List (List ℕ) := unbox8 10 0x22500010196000101930001006600010084000100400001002c0001008d000100780001008c0001
def p43_6 : List (List ℕ) := unbox8 10 0x258000100630001024500010157000100560001008600010151000101960001002b0001008d0001
def p43_7 : List (List ℕ) := unbox8 10 0xe00001001300010159000102530001019800010199000100f20001008d0001002b0001000c0001
def p43_8 : List (List ℕ) := unbox8 11 0x15d000100d10001022c0001002a000100e50001024b000100e10001005000010197000100840001003c0001
def p43_9 : List (List ℕ) := unbox8 11 0xe00001019600010230000100ea0001002d00010085000100e2000100400001008f000100790001008d0001
def p43_10 : List (List ℕ) := unbox8 10 0x15800010228000102320001019e0001006d000100ea000102450001008800010072000100800001
def pack43 : List (List (List ℕ)) := [p43_0, p43_1, p43_2, p43_3, p43_4, p43_5, p43_6, p43_7, p43_8, p43_9, p43_10]
theorem length43 : pack43.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open EflAux0296 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p42_0 : List (List ℕ) := unbox8 9 0x85007b000200e8000d0002023c00720002024500560002023e006d00020085007200580003015a00500002006f002f0002006300180002
def p42_1 : List (List ℕ) := unbox8 10 0x19700ea00020190003f0002008c0089000200eb00080002008e008b0002015b00500002008e008c0002008b00890002008e0052000200ee00ab0002
def p42_2 : List (List ℕ) := unbox8 10 0x241008e000200e6023b000202440089000200ed002b0002000d00830002008e00830002007f00c90087000300e6007f000200ed008700020190003f0002
def p42_3 : List (List ℕ) := unbox8 10 0x20015800020198024a0002019a0060002b000300d900ee00020129010a00c5000300ac008f0002002000600002008f003600020007002b000200ee00ab0002
def p42_4 : List (List ℕ) := unbox8 11 0x1920043002800030198000c002c000302590074000202570040002b0003015200f900020257006d0002006d002b0002019c002500c40003004300260002015c00560002004000740002
def p42_5 : List (List ℕ) := unbox8 10 0x22d02270002019d007800020084022500020193025502580003019e00140002019300f10002008d00d40002008c00e30002008c007b003800030159002c0002
def p42_6 : List (List ℕ) := unbox8 9 0x2b008600020254024700020198024a000201570043012c0003024100430002019600860002015100400002023c00b60002024500560002
def p42_7 : List (List ℕ) := unbox8 9 0x19900ef0002022d02270002022c00430002024f02410002019d0078000200ef003f000200e3002f0002002b00860002008d002a0002
def p42_8 : List (List ℕ) := unbox8 12 0x22e01970002015d025e0002015d0028000200e500470002022c000e0028000300eb0084000200eb00500047000300e5019d00840003015d00ab006200030244002900110003004700b700840003025e005100280003
def p42_9 : List (List ℕ) := unbox8 9 0x226019f00020196002d004000030157019c0002008f007a0002008d00280002025402470002025200f4007b000301510040000200e3008d0002
def p42_10 : List (List ℕ) := unbox8 8 0x19700ea0002002001580002008000720002022e015200020196001800c6000302420088000201940077004b00030257006d0002
def pack42 : List (List (List ℕ)) := [p42_0, p42_1, p42_2, p42_3, p42_4, p42_5, p42_6, p42_7, p42_8, p42_9, p42_10]
theorem length42 : pack42.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open EflAux0296 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p41_0 : List (List ℕ) := unbox8 4 0x85002d015100030049008500eb0003015f0073002d000300eb001c002d0003
def p41_1 : List (List ℕ) := unbox8 5 0x8c008b0089000300ea00e80008000300ef00a900ae00ea0004000f008e00ec00110004008c00ee000a00130004
def p41_2 : List (List ℕ) := unbox8 5 0xed00870083000300e5002b00850003008700e5002b0003019000ca0085008e002b00050083008700500003
def p41_3 : List (List ℕ) := unbox8 4 0xee008400100003002000ee0084000300450020008f00030191002000a50015002b0005
def p41_4 : List (List ℕ) := unbox8 5 0x196004301520028000a000501980192000200030196000a00260028000401920026004d0043002800050152005800560003
def p41_5 : List (List ℕ) := unbox8 3 0x19e015000840003022500140150002c000c00050193019e0012008d002c0005
def p41_6 : List (List ℕ) := unbox8 4 0x23c02450241000301570086002b000300b60235024a00aa00040192024100560003
def p41_7 : List (List ℕ) := unbox8 4 0x22d00ef00860003022c0241002a00130004015200c902270090002a00050013008d004300e3000c0005
def p41_8 : List (List ℕ) := unbox8 3 0x84024b024400030197015d006200e500280005022e0093025e005100280005
def p41_9 : List (List ℕ) := unbox8 4 0x19f00ea008500030196004000e30028000d0005019f019c02250014002800050085002d01510003
def p41_10 : List (List ℕ) := unbox8 5 0x194019600ea008000040152002001970003015200200242004e0001000502260228007200030033015801520003
def pack41 : List (List (List ℕ)) := [p41_0, p41_1, p41_2, p41_3, p41_4, p41_5, p41_6, p41_7, p41_8, p41_9, p41_10]
theorem length41 : pack41.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open EflAux0296 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p33_0 : List (List ℕ) := unbox8 24 0x244008e0002008c022600020085024f0002015100500002024700710002008f02450002023e00b500020060003300020248008d00020242007900020046008b0002008b00350002008000280002006c002a0002008b0061000b0003024f005b000200eb006e000200ec00680002000b004a000200ed0071000200e3002f00020159002a0002001200330002002d001c0002
def p33_1 : List (List ℕ) := unbox8 25 0x244006e0002015900480002024e0072000200e3007b0002008f002800020157002d0002008f024500020196009f0002008401500002006d002b00020084002b00020246002a00020239015e000200ea002e0002023c00000002019000580002024f006e00020243001900020221000b002800030248005c00020080003600020080003500020247007b0002015b003a0002008f00060002
def p33_2 : List (List ℕ) := unbox8 28 0xa1008b000202420073000201550034000202470071000200ea008500020193005600020246019300020192005700020085002800020159003f0002008d00180002008a00a20002023900710002008c008b00020046008b00020238006d0002024200ab00020123008b000202230065000200850064000200e3007c0002008a005d0002007c008a0002008c00e30002024300190002008400720002008b0018000200e100570002
def p33_3 : List (List ℕ) := unbox8 18 0x8f00e000020081006c00320003024c02430002008800e70002024e0241000200e2008d00020158002b00020058002c000200e00038000202490083000200e5008a000200e2003a00020003008d0002015400500002004700320002008a002c0002015b003a0002008c008e0002
def p33_4 : List (List ℕ) := unbox8 22 0x244008e000200810244000202430089000202440032000200ee000b00020240005500020158002b000200e200940002015700650002024100a00002015700670002024900830002019000ed000200ee0087000200e800870002008500c6000200580029000200eb007300020014007600020083004f000200830032000200e300290002
def p33_5 : List (List ℕ) := unbox8 21 0x244008e0002008800e70002024e0241000200eb019700020197005200020158003f0002024100540002024c02420002024900830002015a0244000200e800380002019200ef00020239015e000200e80087000200e5008a00020089002e00020085000d00020086002b0002008b00890002008a00510002008c00e30002
def p33_6 : List (List ℕ) := unbox8 24 0x24700820002008300e1000200e5002a0002015f01940002008c024700020248008d0002024d01950002023f003a0002015d002a0002002b00820002015e00290002024c02420002024900830002008000820002008b00e5000200e0007c00550003024700080002023e007d000200ce00780080000300e400b00002007c008a0002008100290002008d00780002007900800002
def p33_7 : List (List ℕ) := unbox8 20 0x19802400002015d025900020084007a00020225022c00020236024a0002024700710002008f024500020220002700020062003600020085002b000200ef001a0002019100d700640003015800d9000200e2000700020024002d0002008300240002000b0083000200870066000200e80087000200e000290002
def p33_8 : List (List ℕ) := unbox8 25 0x1980058000200e9004f0002024d015d0002019b00730002003b00340002022a00b000020247007100020241005400020196009f00020198004b000200ef00590002008400290002025000d70002008700ad00020026005300020089007c00020074003900020198000f00020225007a000200ef00240002019200ef000200e800870002008900840002004b00460002005d00290002
def p33_9 : List (List ℕ) := unbox8 25 0x24a01920002019c00790002024f02400002008f0245000200ea008500020024008900020196004e00020235009a0002002a00230002023a004b0002000b005f00020221009000020020002e00020070008500020083007000020039001f000200e400e3000200a9008d0002008800100002007100880002004f002a0002008d002300020016008300020083000d0002001200330002
def p33_10 : List (List ℕ) := unbox8 26 0x24a01920002019902450002024b007a00020226015c000200ef000a0002015000d10002006d00ee00020022002b00020022008200020151002200020245002100020198009400020082002c0002019000de00020199002b0002019e00680002019700440002019c005900020068002800020198004a00020225007a0002015c00280002008c00ee000202440074000201900058000200e100320002
def p33_11 : List (List ℕ) := unbox8 21 0x19800580002022f00b600020085024f00020157006500020231019700020193003c0002019e02460002019000f200020241003f0002023e00b500020198004b0002019f005f00020193002100020084002300020225007a00020247008200020011008400020068002b000200120032000200e100570002008c008e0002
def p33_12 : List (List ℕ) := unbox8 26 0x25202410002024a01920002023a00720002008d024a00020085024f00020246007a0002000a00220002024100550002024500210002024600570002006300230002023e00b5000202450056000200860043000200bd0086000201920057000201980094000200d300700002019c00590002004d004000020020002e00020086008500020190005800020247002b00020247007b00020159002a0002
def p33_13 : List (List ℕ) := unbox8 26 0x244008e00020152022700020085024f0002022c02440002024b007a000201990241000200e000ef000200d8008e0002002100ee000200d800ef000200a500f20002002100b20002002a00230002008600220002001900140002001a0082000200600023000200e1007a000200aa008200020082002f00020225007a0002008d007800020159003f00020244007400020068002b00020159002a0002
def p33_14 : List (List ℕ) := unbox8 27 0x152008400020256007b00020259025200020225022c00020221024a0002015200440002015901920002024601930002008401500002019301590002019e0246000201990241000201990152000200e000ef0002019800120002022700140002015000d100020245005600020157002b00020086003800020157006700020192004000020246002a00020086002b000200d6008c0002008c00e300020159002a0002
def p33_15 : List (List ℕ) := unbox8 26 0x15300320002008c022600020256007b0002022400410002023400280002015d003c00020024008900020198001e0002019d000300020196009f00020196004e0002008700250002019600920002008c0024000200e1002300020082007c000200ef000a00020151002200020082002c00020199002b0002015d00260002023b00730002007d008700020058002d0002003a003600020033002a0002
def p33_16 : List (List ℕ) := unbox8 24 0x22800db009d00030255024e0002024400320002022c00a00002024b00b10002024e02410002019100700002011d00eb0002019d00c000020084006c000200e5007d00020088002c00020196004e0002008c00240002006200360002024601930002019e02460002006d002b000200270029000200e1002a000200e200280002008c00e30002023a0050000200eb00510002
def p33_17 : List (List ℕ) := unbox8 22 0x244008e000200e1001000020234024b0002024f024000020225022c00020237024b00020221024a0002025a0240000200d102300002024e01960002008f0245000200e1024100020230000b000200630084000201570092000200ea00850002022100960002023e00b5000201530029000200e5002a0002015c00280002008500290002
def p33_18 : List (List ℕ) := unbox8 21 0x152006200020085024f00020247007100020246007a0002019f002d000200ea0020000200250067000200e4003400020088007d0002024e01960002008f02450002010d01520002015100400002023000f800020088001000020041003400020159003f0002000a005e0002008300320002008300580002008d00180002
def p33_19 : List (List ℕ) := unbox8 26 0x8f00e00002024a019200020085024f00020256007b0002008400eb000200e500e20002023f024a000200e50193000200ee019300020192003d000200e500ad00020246007a0002015700650002019f002d0002015200440002019600920002025401930002015901920002019e0246000201510040000200b4008f0002008c02470002015c00280002008d007800020159003f000200eb00510002
def p33_20 : List (List ℕ) := unbox8 24 0x244008e0002024b00b10002022a02440002019900840002022c02440002022a015100020256007b0002015d0259000200eb01970002002800870002024f02400002008400eb000200e500e200020234007e000201930038002f00030240002c000200eb002f00020197022c0002023400280002019300560002019e0246000201980094000200e1002a00020084002c0002
def p33_21 : List (List ℕ) := unbox8 23 0x244008e00020253024e0002022a00b00002008d024a0002008c022600020085024f00020153007b0002002e008d0002022c02440002024f02400002024b007a00020240002c0002019c00130002008f0245000200e10241000201990241000200e000ef00020199002b000200ee008700020085000d000200e3002d00020159002a0002008c008e0002
def p33_22 : List (List ℕ) := unbox8 24 0xe500350002024d0242000200ea004b0002015a00270002024e00720002003b00010002019c007900020246007a0002005e002d0002024e019600020027000b0002019e02460002006d00ee000202450056000200ee00110002023a004b000200e20053000200790080000202230065000200800028000200ed00710002001100330002005b002f0002003500280002
def p33_23 : List (List ℕ) := unbox8 25 0x192007700020253024e000200a500860002024a025b0002019702420002019a024200020154025b0002022c00a00002023401530002019e005e000200ef0020000200e600890002024c00e60002008800e7000201520033000200ea004b0002023a0072000200eb01970002024e01960002015901920002019f005f000200ef00330002024c02420002015a02440002024f005b0002
def p33_24 : List (List ℕ) := unbox8 25 0xe501950002024a025b0002024c0243000200ea0026000200df00870002024a0021000200ea01960002024200730002019702420002008902450002022a02440002022c024400020234024b00020199001f00020197022c000200eb00e40002019301590002024500210002019f005f0002025b00260002024d019500020087008a000200e5008a00020081005f000200eb006e0002
def p33_25 : List (List ℕ) := unbox8 24 0x25201c20002008a00a10002019b025a0002025500870002023000860002019a008a00020253005b0002024d02420002019300760002024c02430002019a02420002023a00720002024e00720002024e02410002024f02400002025902520002019902410002023000f800020198004b00020198004a00020087004b0002015d008b0002023b00730002008a00a00002
def p33_26 : List (List ℕ) := unbox8 23 0x8102440002025202410002025d0154025a000300ec00830002019d00e2000200e500060002008f00070002023401530002008800e70002000300e6000201520227000200e2008d00020198024400020152005800020159001a0002019f005f00020198004a000200e5008a0002008d005a0002008300320002008a006c0002008a005d0002024300190002
def p33_27 : List (List ℕ) := unbox8 26 0x15e00230002008b0058000201560154000202250081000200eb007500020244008e0002015600710002019200770002008102440002008100070002008f00070002024c0243000201590048000201980240000200e2008d000200e500e20002025a02400002011d00eb0002008d00e3000200bd00860002024900830002024400740002023b007300020083005800020238006d000200ed00710002
def pack33 : List (List (List ℕ)) := [p33_0, p33_1, p33_2, p33_3, p33_4, p33_5, p33_6, p33_7, p33_8, p33_9, p33_10, p33_11, p33_12, p33_13, p33_14, p33_15, p33_16, p33_17, p33_18, p33_19, p33_20, p33_21, p33_22, p33_23, p33_24, p33_25, p33_26, p33_27]
theorem length33 : pack33.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open EflAux0296 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p32_0 : List (List ℕ) := unbox8 30 0x8f00ec008d0058003300310006007200ea008001590018000500ea0033004e002d0004023e023c0245007b0045002f000600e8008b007b003b0080000500e8007500eb00a4008e00370006008d001c02460085007100180006024802450072000600040080003b004e0013003600060006008f00800050008e00280005015e0058008f004900300005000000e00080008d005d00320006001800e00080008d005d00490006008c005800320006002f00110006000b005b008c0080001d0005008b00280033004a002d00130006008c00280033004a002d001300060044015100e0005b0035000500e8007200370012002a0011000600e8023f008f0051002a000500790080000b008500450005023a015a02260194005b003300060151004e005b0043002a000500ed00180000002a0004008000e00005008b00300005008d004e004500000043001300060085007900320046003c00050006000d008b008c002a000400e80037002a00330032002800060151008000630043002d0005
def p32_1 : List (List ℕ) := unbox8 29 0x7200ea00800159001800050157007b004e0028000402470222015b0073008400720006002b0068015b005800480005022101500157002e002800050159007500050044002c00280006019600790073001f0030000500800049004e00100028000500e900800084002b002a000500e300680019002a002d000500e3006e007800510057001f0006004e015e023d015b0058004800060196008f02450047002e0005001f022201590005005a008000060239004e00720042002d002b00060196006e00480030003a002e000b000701590150000400840048001d0006015700480072003e002d0005002e008f024400780010002b0006002b008400570018003600050248024500720006000400ea0073003b000c0058000400060013015b015900ea000b0005015e0059001f0004003a002c000c00070080001d00060051002a000500ea008f004e0072008000050244000b004200300006000500ea002a0028001f00040005008f00580049002d000b0005
def p32_2 : List (List ℕ) := unbox8 36 0x8d0072008500e3004b0005008d008a00cc008400280005008c0010008b008500290005008500be009a004700290005005c015a007c008c008500290006004b006c022200eb008a0005007200ab00d6008d0030000500290046008c0019005c00350006008a00ab0158008c007c00470006008a0005006d003e007d001000060085005d0073005600280005008b009a007c0046003f0030000600e000aa0031004a002900280006023a004b008500680031004a0006002900e2001c00850071001800060226022301550046006400280006005c0005008a005700290028000600d60018008a001c001d000500180005008a003c0046002900060155003100710046004700280006015a00be008c00180069000500040018008b0028000400e1022700560047002800050070004a00840011002800050084006d00ab006800640029000602430057001c003c005d000501540085008a005c007000050046008d008a0084007d0005003f003d008b005c0057001d0006015800e2008b007d0028000500e00073007c003d005600290006008c0096006900c500b00070000600eb005c00720018003d002800060073006c022200eb008a004a0006006900a00047008d003f0028000602470222015b0073008400720006
def p32_3 : List (List ℕ) := unbox8 29 0x8b00e50156019000eb0005008300e5001f0001008f0003000602580192004a008b005a000501580153008c002e00040197008c02440038005100050084015d008f0047002b00050190015f01970037004a000500ac008400640018001a000500ee005200ed008b000a000500e5008a00ec0052002b000500ec005000eb0057002b00050086015f0239019700e9000500ea008e0054008c0050000500e00081008e004f0032000500810040008400290004001f015600e70001008400300006008100e700130083002b0005000d015a008f0089004000290006008b0047000400160003003500060083004f00010011004700290006001a008400e7008e000400300006002b008f004d003500370005008c00a400030050002e0005008d006b00580040002b00290006008a00300040003500110005008a00320008001a000f0013000600830006004f004500080037001d00070029004a00d6008d003000050084000600bb0057001f0005
def p32_4 : List (List ℕ) := unbox8 34 0x159001400370056000a001f0006015900e00065002b00040029015600870056008100050076015e004f00bd006c0074008f0007000a00e80083007f0081000500e00081008e004f003200050074008e00870055003f0005002b00e80083007f008100050003015e00f9004f0074008f00060003005e0087007f002b000500ee0220007400ed00730005008f002b006900320004024301570226005600290005015c001a00730045002b00500006002b0089003d008e003a0005005f00ae00850081003f000b000600e8007500eb00a4008e0037000600e5004600bd00480004006100290007001a0048002b0081006500050074003f00690081000b0029000600e2004f004000310004002900950089003d008e003a000600ee009800e500810076001e0006005d00730083007f00550005008900b30073006300110034000600e50031002b003400290005001e008300030081001400290006008700bd00040061001700050085000b00690073004500290006008e0075005f000a002b000500e600850087005e0058000500870073005f0056006300110002000700e0007d003d003f007300310006007500890048007f002b0005
def p32_5 : List (List ℕ) := unbox8 31 0x197008c024400380051000500e7015c015d015b008600e80006015b015a00890051002b000500e300e500e800870089008b0006008700a9008b0015000a0014008a0007015e015d00080057007f008a000600e90192008c007d00520005008e007d008300880085000500e5000f00ed008b0014008a00060238015900eb00ee0088008a000600c800ef00e8007f000f0005002b00ea00ed00c80051000500ec002e000d0087008c0005015c005200ef00e30017003d000600e5008a00ec0052002b000500ec005000eb0057002b00050086015f0239019700e9000500e6008a00e8000e002b0005002b00ee0083008700570005015c01590086002e002b000500830085008900ec00e90005008a005200ef00e30017003d0057000700e700e9005700e5000a0005015d0085007f0014008a000500e8007d008300140088003a000600ea008e0054008c0050000500ec015c015d015b008600e80006019500870008002b008b0005002b0239019700ed008c00e90006002b0089003d008e003a00050013015b015900ea000b0005
def p32_6 : List (List ℕ) := unbox8 30 0x2400080008d008b000402380082008000e000040029019500e4008200800005015e0017008c0029005400800006007900e5008d00e40083000500e900cb002a007d008200800006023902460194008300e9000500e50195008d007c0028000500e600290082008300810005023e0016019500e00055002b000602470081008a007f007d000500e7015c0241024d008a000502430008007800820029000501950238008300540055002a00060016015e023f00e9007d002a0006024202380029008d007c002a000600e8008b007b003b00800005015d023e00e50054002a00050082008d015d0079000402460241007d002b002a00050083015d008c0079007b00050249007c007e0082003a0008008a000700e500e600790080003a0078000600e4007900e7008b007b003b008000070240007a008c007c000400e40242007e002a008100050243019500e4015f00820005015d015e0082003b002a000500e900aa001700800054008c00060238008d024700e800e901950006
def p32_7 : List (List ℕ) := unbox8 31 0x2b015e02300060000b0029000600ef00e800830015000b00600006002d0084005c000f00180005008500130020000d0033000500e201960020015800710005019600a600270015002d00050087005e004f0024000b0057002900070087022000970191002b000b00060198015800ef002d0029000500c300c50085002400830084000601960006000f001500290005002b0024008f000500060005008300b90071003e002b0005015d009d022000ee004b0005019100c5000b002000910066000600ef00730020002b001500050191002600a60062002900050084002b00270024002d000500ac008400640018001a00050198007300270024002d00290006006700270084001a001b000500450015004b0083004f00060006015d00e0002700830033000500ee00620066002700570005000600870062000b00240013000600060087023600e800590058000500e201580085002b002d0005000d00e0008f0087005e003300580007022402270066008f0029000500e200570060003600330005002b00ee0083008700570005
def p32_8 : List (List ℕ) := unbox8 32 0x240089022a00ef022100050084003e022701980057005100290007022c024700ef019200040192004e0089005e00330005002e00e8015e00e500120005003900e5000400e20034000200580059000800e2015700080087002e0005019202210023015d0069000500890026004c0051002b000500840073005c003b00430005015e0196008d006000450053002b0007019800bb000200450043002b00060084003400080023002e0058000600e50026004000120002004a00060087004000360051001800330006015d00a9022f02330052007a0006019b0220004b002400e5004a00060087004a005c0052002b000500e802250084005d0005001800060087005800460054004c0005008700460023002b00330018000600e40225004600450029000500e5005c00050052002b000501980023003400090043002b0006005c00e500e20034005800590006000500e8000900e50012005100060089001b005c0008004300050196000800e800e50051000500840043004a0034001800050084004e002b00360029000500e800ac00b90036003e002b000600e200570060003600330005
def p32_9 : List (List ℕ) := unbox8 31 0x8800e20059002700e300050020008901570083005d003300060089004100270023002e002a000600e3019a00ae01570067003b00060024008d0079005d000d0005002a00ae00230088007000050157004100200023002e002a000600e400740055004e0010000500e300740055005f00390005008800cf00240083005d00740006001a00880024008d00040227022100200088001f00050190004b007000090055002a000600e30225015e004e001a004b000600e30059002a003b001f0034000600e200e3007400e0005d003300060085002600120043002a000501570070004f0055000d000500f10023008500a1001a00340006008d0016001a00260043002e0006002a0221015e00900039008d000600e300390071004e00340010000d0007007400af009a00880010000b000600e2005f00e300200088001f0034000700e300260062004f001f000500ea002400e000710083000500e3019000ac0089000b000500890227006400880041002e0006008500790053005f00390034000600ee00e200e0002a00430005006700640027008300330005
def p32_10 : List (List ℕ) := unbox8 30 0x1960040002b00260022002800060082004400220021002f002b0006002100ee00450038001a00140006009e0198015c0058000400820021003800390045000500e00151004a005d00ee000400360007008c019e002000e000680032000600820198019001990043002f000600ee000400250007002f0005002800c40045008c003800050190002500020045002e00050193015f01990045002b0005019e004d0026002b00430005015c01970244000c0053002f0006022b00200197004b009a0005019e003c004a00320004008c004d0026002b0043000500e1001f00370043002e0005019e004b0002002f000a00050190000c005d00250028002e00060199000400ef0059000400820032002000ca00070005008200aa00430020001a00050197008c00b2000c0082003c000600ee005d004a001a002f002e0006019000a5007400380028002e0006019600e000aa0063002800050190015f01970037004a000500ee0056001a000a0032000501900068004e0036001100280006
def p32_11 : List (List ℕ) := unbox8 30 0x23015e0228008600e300050255023e02530241019300050150023102370246008e0005008c019801590043003f0005019000b50021007000040058024700860072000401590070002b0053002c0005000e008501590011008d00570043000700d70085000c001a003400050085019f015e0039002b00050082002100380039004500050197007b00e10066003f0005008500dd00020040002b000e0045000700dc008500110057003f00430006008600230036003c002b0005008200a9019e0040002c0005004b0198019600c7005f00050082005d005f0009002b0005019300230032004000090043002c00070196004e0070000c000900570006008d0072008500e3004b000501570072004c002b002c00050084007b0021001b00390045000600210082000e007a0004008200dd0085006800040094019800c9000e0084003c0006023d0241008e00090053002c000600850070004b005d0014002c0006008e001a0009000e00320005015e004000ad0070001b000200320007
def p32_12 : List (List ℕ) := unbox8 29 0x196002800430152004000050157007b004e0028000402460022024100720004022102460009000a002c000501590152002a008d007a0005008d004b00200057002c007d0006019000b50021007000040198023a022f01570063002b0006015201570190004e00580005002b00510009008500bb005800060051022100250192007200c40006008602210025007200c4004b00060196005700220023002b0005008600bb0021002c006300050085002600510028002c0005008d002000220023002e002b00060058024700860072000400850065007400260057004b0006015100510027007d00020005009e0198015c005800040086004e0025007a005300430006008500630021000a004d0005007a008d01590247002800510006000a0157007a0086002800050070004b00850043005100050085002e0065005d00860005023e004b00700055002e000502460241007d002b002a0005015c01590086002e002b0005
def p32_13 : List (List ℕ) := unbox8 33 0x198022b015900ee024400050199007a0085002b000400850152008e002a000400ee00e900e3010a008d00340006001900c4006800820085000500d800e900e3010a0068008d00340007022c022b002a00140085002b0006002200c400680082008500050082004400220021002f002b00060085002a00a4007a000600050150000c00e900ef00380044003f0007002100ee00450038001a001400060082002100130043002b00450006022500df00210043002e00050021007d00ee008d0014000500e3019b00560082002e0005001900f2008600b600820038002f0007001900860082002a002b000502250004007a0023002f002b000601590109010a00cd002e00050226019b002200e3004c004e00060086001b00750011002a0005008d00220021002f002b000500750199010a008600360082001900070038007d004c008600650034000600e000d8002200130043000502440085003c0055002b000500e90118004c0074002a002e000600750012004e008d0011002f0006008200a400230060003f0005008200210038003900450005008600230036003c002b000500820198019001990043002f0006
def p32_14 : List (List ℕ) := unbox8 25 0x199023f019800ef00e000050157022101960241007b002a0006019f022601570056002b000500860157019f01980246000502580063022d0199003f0044000600ef0063022d0044000400e30193019d00ef02210005015700d4022b008d002c0005008c019801590043003f00050152022b008602580221000501920225019d00380055002c00060159022501520053002a00050252023c0150022601960005015001930084002b002a00050198008400e30063002f0005000a0193019600ef0038002f0006022c024700ef01920004001400860198019e015000cf0006006000860198019e015000cf0006024a025300610043006600050084015200780039001400650006019202410084003f002c00550006023e023c0245007b0045002f0006019301500053000c002a00050152022502410060002f0005
def p32_15 : List (List ℕ) := unbox8 27 0x301510087001b0197000500e10073004c0032000a00290006022701980023015f004e0033000600820196015f00700075000501960040002b00260022002800060089003200cf0025000d002800060087019600290227003a00100006008900030028001b0010002a00060010022801510028000401970089002500ef007300330006008700260022002900280005004e0029022700890010000501990023001b002b000d0005015100e100420087002b0005008c0025003c000d00360005019d00220063000a0042001e003600070199002700ef0004003600050198000b0023003a0032001900060082000301510072008900360006015f015d008c00380028000501530071006d0015002d000500890003003a002c00040019000600e10004000a0033000500100006022700820065002a004200050199000400ef00590004019600a600270015002d00050198007300270024002d00290006
def p32_16 : List (List ℕ) := unbox8 34 0x22a02370028024b000e00050050015d00eb00840047003c000600eb022000e2007d002b0005000b0084019300eb000c0005002700e200e5004e0033000500e2002400130010005400360006008400d4005c001b001e00100006008c01910153000b002b00050220015d00e2009d004e00050088002c00a00004004e00330006008900a30024000b000e002900060036006b00880028002c0005002700e30084000c002c002a000600e3023f002800e1002b00050235001e005c00e3006b00050191022900240196006a006c00060089002800eb00e1000e0005019b005c004e00170028002c0006019300e200130011002a0005019b0088002c019e003a00290006015300880196002700eb006d0006019b004e005c0046002c0005019e002b009c002a0027002400290007007000eb019b00db008c00840006019e004f003a001100280005009d0084000e0028002c000500270089000c0047000400330006008900700017001b00130005008c002400e10089001e0005008400c100b700a0007d003c0006006d000b0089000c0017002c0006001b001e008c0050002c00050084004e002b00360029000502460241007d002b002a0005
def p32_17 : List (List ℕ) := unbox8 35 0x240022e0085015200ea000500aa0224015600e4015c00e100060157022100850047002b00280006008f008400e4003c002a00050085022c01570029002800050157023100e100e400eb0005019c0224015600e4015c0005022000ae005400850061004400060197019c0156022400e1000500850152008e002a0004015200840054002a002900050047008f015c00550028008e0006019c022c008f00b7002a00050236008f022f025a01960005022d022400e00011002b002a0006004402200237004700280005024e0196022000cb015600290006015d0010023400110063002a00060152022c0220015d0004019d008400eb00e4008e0005008400aa0096022e008f00550010003c000800620230008f0055003c0005008e015700eb0054003d000500af01530054008500610044000600e40050022d008e00110005019c0093006300ea003c000502400046015c00ea0028000500e1023f02400044002b00280006000e00e0019600e4002800050050015d00eb00840047003c00060152022100850047002b002800060084015d008f0047002b000500af0221006100d10084000502440085003c0055002b0005019600e000aa006300280005
def p32_18 : List (List ℕ) := unbox8 36 0x19700e200ee002d0079000500e3001f00a0003b002d0005008f0230006200650028000501510197024f023c008f0005008800e20059002700e3000500e30079005f004100320019000600e3009e008f008d0018003200060152001901570058008300330006008f0020005600270050002d0006019c015100880028003b000500e30092007f005300090071004e000701990067015e0157000a0005022500ee0197008300700005008d015e0088000a00280005019600200041004b0009003f0006008f00ee00e0004000280005008f00250014004b003d00050085002d005900370033003b0050000700ea00670037003300090050000600830056000500270050002d000600200226001800e400320005008800020018004100050033002d0007022500270151008f004b0005008f005600250028003b000500e000790046003f001a001900060157007b004e00280004015700a60025008300850005015900250034003b000d00050157002000670037003b0050000600ea0025004b00180009003d000600e2008d00ee002d0079000500e400790032004b000900050088003f0037005600320005015100510027007d00020005008d0072008500e3004b0005008500790053005f003900340006
def p32_19 : List (List ℕ) := unbox8 29 0x196019f019c015c0193000500e2019f0224015c000401960158015200e500e0000500ea008500ee0158015200e50006008c022600e501960159000500e2008c01920052006500050157008600390028000400e50192003e0086000e000500e200ee01510044003d0005019e01960151000f0028000500ee022600eb0220019601590006019302460052005600280005019c0158006200ee001500280006022b019600ac00ee000a002d00060226019f00e50056002d000500860015022001510040003d0006008f023000620065002800050085019700e200780065002d000601570044022c008f00100005023400ea008c0013000d0005024e00150085019c0060000500e300ee008f0062004000460006023601510084008600e00005022400e50038007a00510028000601570196008c000a002d0005008c00ee0079003900850005008500ea00e2005100400046003d0007007800e0008400ee0038003f000601510197024f023c008f0005
def p32_20 : List (List ℕ) := unbox8 28 0x150023102370246008e00050197022c015d0240023d00050062022c015d0240023d00050197008c02440038005100050151023d00e5007f002800050246015600e5007e00290005019900e2022a024b01930005008e015d007b0038008c002c00060240023400e10066005100620006024002340246000a002900050240002c0087008e00040084003e022701980057005100290007022a02370028024b000e0005019901970240024b024400050193023400cf019d000a00290006023d0234022e024600e300050199022c0156000e002c0005019e00e201980078002f002c000600420237006400eb007a00050199019800b4022e0156005000780007022700e1007a0029000402440156015100e500e2000500e200e5000a00840078003800060193015000870042002a002f000600110227024000410029000500eb0246001500e5005000050224008e0087006000290005008c02440246006200290005
def p32_21 : List (List ℕ) := unbox8 28 0xee008c0084003f0042002c0006024100e100870064003e000500e100ef007b008d002d0005008f015900e10054002d0005022b0084003e002c002a00050084022d0086023e02260005019d022c0245008500e000050252022601980043002b0005008e00e200ee00110054002d00060198022b015900ee02440005022f022d008f0042002e0005023f022d0086023e022600e30006008c0158008600ad002b000500840079022f008f007a003c0006023e022c008500120042002c000600e1022600ef007a0042002d00060199008e008c00ee00e10005008d00120199006400e300780006007a00e200e1000c008700540006003c0085022b00e200790005015200ad0078008400430012000600ee0226008f002f000d0043000601580153008c002e0004023f023e024000790054002e002a000700840244015800e200040240002c0087008e000400850152008e002a000400e201580085002b002d0005
def p32_22 : List (List ℕ) := unbox8 32 0x4b019e0020015a00480005008000ea0057000c008800280006008800ee00e600710032000500e2007002200071003200050080000b002d007100700005019700e200ee002d007900050150002500ea00e600710005001400ea015a00eb00790005008000d60003004800190010000600e200d20035001c0009000b00100007019400e500390065002f0005015200250014005600190031000601580079001c001900090010000600e20079001c00190009000500ee002701960088005b0005015000280070005b00460043000601960028004301520040000500e200c400da00430028000501580062005700030027002f000600e20025000c00170018000500ee007100780017000401520079002500200018000500e600e200ee002d00790005008000720048000b0010000500eb00710031000400140011000600ee006a00010028002d000500ea002f000400190032000b00060226019f00e50056002d0005019c0093006300ea003c0005002700e200e5004e003300050196004e0070000c00090057000600e500e600790080003a00780006
def p32_23 : List (List ℕ) := unbox8 29 0xe6019b019600eb0221000500ea022c0226019401550005006a019b008901970072005a00060196022e019f008900e601920006015301960035004e008800320006019200e50004015a005a0005004b019e0020015a0048000500e70196019700a4006d0005019b019200000048003200050152019f0242023f0155000500e600a0015900890035005b0006015200890020019400480005019b019e023a015b00040089022600a4009a006d0005022c015a006d00a40158004b0006019e0155005e0159001e000500060153022e022c015801920005019a00d8019b015900a400050006008800250192010e00eb000500860226019600a4006d0005019b0153019200a400050005005a023200e6000100eb004b0006005e001f015400ea0077000500ef006a007302420004002500e7008000e501580005019200eb008000e5015800050159000500720088005e004e006b000700ea00e70048005e0086003200060192015400c4007700b9015b000100000008
def p32_24 : List (List ℕ) := unbox8 28 0x24a02260227008a00040243019f01590087022100050243008900ef02210197000501530195019700760081000500e5022a02260227008a000500ea01530086022600e501550006019501990242006c009d000502430026013b0159000400ef0221019600760073000500e5019b009a00da01970076000602330242008100eb019600050024019f015900e400ea00050024019f0021008a00890005005f019f006a002102330087006c0007001901960159008a019500050153019f015900e400ea022100060199005f00ef024400a00005004a022901930087009d0005019b00270086019300bb004a0006022c00870026024500a00005019f0032022f002600e4006c000600ef0026024200730004008600fd019300a0008a0073000602450089008700e500320034000602420197006c0159006e0073000600e4024200e500a5008a000500ef0193019600eb008a0195000601960222009b00eb00320005
def p32_25 : List (List ℕ) := unbox8 25 0x243024d023f01920004024c024300260240007700050087024e00250242005b0005008a0254019a024c0242000501930240004a015c005b00050231019b0258024c024200050193008a008600270099004e0006019300df002402420076000501980004008a0243007200050087019300250072008a00050255023e0253024101930005024d00da0024024000a100050087023f023a000500a50073000601980193002700df015d00050006023f0199019200a500a4000501980252024100a000a40005024c0026002502410077000502540253008b0240008a000500a0008a0087015c005a0005024d02300025024100a1000500870241024302420004015c00bb0243008700fa0005024f02420099007300720005008a004a015c0077000402580192004a008b005a0005
def p32_26 : List (List ℕ) := unbox8 39 0x7008f008100e300480005000700d90153000300840081005a0058000800d9008800ee008a001e0005008a0198015700e401500005005f0153000600840081005a000600ec0084001d004a008d0037000600e4006e0156004d00e70002000600e50153019a015200e701540006001900e000e7005d001c0000000600de00480058008d008800040006000400e000e7005d001c000000060000015100e0004d008f00370006008f01510030008800020005001e0153015200e700e6015400060156015200050081008d00030006008a00e40081008d0003000700060002008a004a00e400810035000601590030004f0088001f00000006019d015100db006b008a00000006005d0225008f0083004a00000006019d0225015c0150008f0005000500840098015700e700690000000700e6006e0156006b004d00e7000200070152015900e2008400e900e30086008d000801530198006b00e200030005019800db0083004a008d001b0006001f00de019a00eb0006000500180058008d005d0088000500e6015600ec000400190005004f019a015200e7000400e4008400e300e00086008d0006008300e5001f0001008f00030006001e000700e600e1001a00000006000001540150000700e2001e000602440156015100e500e20005023601510084008600e000050157023100e100e400eb000500860157019f01980246000501590150000400840048001d0006
def p32_27 : List (List ℕ) := unbox8 31 0x24001920154008601910005008d00e200ed015e00e5008e00060240008600e50156019000eb0006019102200192022b015600050023015e0228008600e3000500e50076008d00810007000500070086019a0023008e006b0006001c008f008100e30058004800060007008f008100e30048000500e2022800830156008b00050243023e00710083007400050076001e008d007401900086000600e20228024300ed00ec000500810233002600e400730005005f019200e500b8008100050023008b00ec00e400350005019a01560026008b0031004800060228004d019200ed004e000500e50075005f007100e2001e0006002600a100eb019a0069000502200023008f007100750005004e008e00e3008d0073006f00060228007300ee008300590037000601980026008d00e3001a004e0006024000e40154022500810005008b00e50156019000eb000502400150006d0076006f00050159023e00c00192008b00730006024c024300260240007700050198022b015900ee0244000500ee0220007400ed00730005
def pack32 : List (List (List ℕ)) := [p32_0, p32_1, p32_2, p32_3, p32_4, p32_5, p32_6, p32_7, p32_8, p32_9, p32_10, p32_11, p32_12, p32_13, p32_14, p32_15, p32_16, p32_17, p32_18, p32_19, p32_20, p32_21, p32_22, p32_23, p32_24, p32_25, p32_26, p32_27]
theorem length32 : pack32.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open EflAux0296 (unbox8)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p22_0 : List (List ℕ) := unbox8 24 0x2590243015a015600e900d500d000c90008025e025a025802450150012c00cc00ab0008024f024e0249024702440191008a0007024e02450243015500c300a200790007025e02440222012d008c0074006f0007025e0247023a015e0150008b00630061000802490248024602430148007c006300580008024f02460224015900b5008e0060005700080246024201950190015000a4004b00070249023c0238022301970155015100cc00470043000a025901c4019000fc00e900e300b100aa00350009024802460158015600a5003d003300070259024802450196015700ea005900300008024602450243023d015b009d0084002b0008024e02490196019400e100e000cd00290008025a0248019200fc00ed00c800c100ae00a1003a0029000b024f0224022001c4012d00cf00a900a000340029000a02460245019401910154004e001e0007024f02480245024200bf0092005b004e0044000d000a024f024e0247024600a600460032000d000802590247011900ed00d300a6005a000a0008024602440156015500e0005a00040007025902450243023f022301580154014a0119004a0004000b025e02470244022000e900c2003200000008
def p22_1 : List (List ℕ) := unbox8 25 0x25902430240015600e800c90094000702490246024300ef00e800cb00ae0089000802590243024001c400a1009e008500070258015a012600f400ea00d300c6008100740009024e024000ee00ec008a007500740007025802380192015400fb00a3008f008c00860071000a024e02430151012600e90092006e0007015b00fd00f200e700e000ba00870085006500090249024000e700e200c300b400570007025a02590246023c022600e00094008600610056000a025a024402430242024000b8009c0048000802460226015a015100e500c400a000950040003d000a025802420241022600eb009c008c003600080246023c015900ea00e60085004900360008024e0242024100ee008b00870057002e000802430220015900e700970034002c00070244024302410223012c00f20087002b000802440241015900ef00e300b60085002b0008025a02590244015d0148012900c8009000710029000a024b019700e700e3008f006300520029000802430240023c022200c8008600170007024c02410240015e00e800cc00c80016000802460244023b00d300c300890084000d000802490242024100a4008c0037002c00080008024c024402420240004c003f000800000008
def p22_2 : List (List ℕ) := unbox8 25 0x245024202410193009d009c008200070246024100ec00e400c5007c0006024b0240022500e900e800cb00a400780008024c024a024000d400c700b000a7008d00710009024a0248015f00f600e400c200b10098006e0009024402200194015d015c0155011800990080006b000a0247024402400225022100cb00620007024a02430240023d0221009600540007025a02430242023900c300ad0098008d00500009024702440243019500c5006a0041000702400194019300e500c40078006e006b00400009025a02490244015500e800e100ca0079003e00090243015a0153012900c200b0009f007f0076003e000a024702410193015f015d00d500d400c30070003e000a02480246024302210082007d00380007024d024902480246024200a4008c00370008024b02470129012500e000b8007800740040003f0036000b024b024602450243015200ec006b003300080246024502440242023800f4007a002f0008024d023c011900ad008a0077003a002b0008024b0244015e015d0118005c002a0007025a024b0244024100ed00e000d4008b00510029000a024902460245015b00ed008c003a00290008024a02470220019400830080006100280008024a0245015f0125008b006f001d001b0008
def p22_3 : List (List ℕ) := unbox8 29 0x24e024802410192015b00e200cf0007024b024a02440190015e00e000cd0007024f024b02440242015b00cc00c90007024f02430240023d019200ef008f0007024b02420197019500e500e3008f0007024f02460242019600ed00eb00e8008d000802470240023f00ee00cc008700840007024f0241023c019300ec00e700e000830008024e024b0249023e023a008a00830007024e024c02490247024200e00082000702450242023d00eb00c90085008100070247024201930191015e015c00800007024f024a024200e600e500cd00b400800008024c024402420241023b0238015c00880080000902440243023c00ea00c8008400800007024a0249024100e2008b00820081007d0008024f024d02460241015e0086007b007a0008024d024b02450195015d00ad008b00790008024602420238019200ea00ad0056000702430240023a019000e800af0053000702440197015b00e500b3008e0089008600380009024c024301970196012d008a0085002e0008024e0242024100ee008b00870057002e000802430240019500eb00e100b2002d0007024c0247024300ec008900820052002c0008024b0244024000eb008e00850055002b000802460240023800ca008b00820081002b00280009024b024702440240019700520028000e0008024802450241024000af0084000a0007
def p22_4 : List (List ℕ) := unbox8 23 0x25e02580253024d02400191012900e500b700a8000a024f024a024500e400e300c700a200850008026d0245024102240190015800da00d900820009025902520250024c023c0230019200f4007e0009024f024c022f0224019b019001480068000802530250024d0241019b015e0158012500ba004c000a0258011900fd00e000d200d000b200ab008d004b000a0269025401b900f100ea00e400b200830071003b000a0269025902580241019a00ef00c2008400340009024f02470241023e00cc008700850079002d0009025e025a0258024500ee00e400af008700390029000a025500e300dd00a80088005c002900270008025a02550245022000ef00d8006b00240008015d00e300c0008d006600450024000702690247024000b4005700230006023f023e0231023001290127010700fc00d4002e002d00240020000d0259024502270220019800e80023001e0008024c024100e800ae008400690052001a00080254024f022c0229019a015300e000d500aa00790016000b025a024d023c022100b900a4005d00130008024c023c023a0235019b00c500a0006200540046000d000b02410236022d022a0227019000e4002b000b0008000a024c024700ef00a30089007a005200020008
def p22_5 : List (List ℕ) := unbox8 24 0x24c0247024602450244024100c200070254024b015f0118010a00d400b500b2000802520250024702450244022500d300940008024601970190011900f100bd00bc0078000802590244012700d400c700c300a90094008c0075000a0254024f024101990193015900f100ad00670009025702450241022f00d4008500600007024f0244024100f600c300ad00720059000802500245023f023a0190015f00ef004c000802580257024f02410232004a0006024c02450224019e019d0129003c0007024702450150011900ca00850065004e00430036000a02550245019e0197019300a9005d003900260009024a022d0221019c0196019200bd00bc00720025000a0237019c019301260068003f002e002b002800270023000b0268024b0246024100b5007d002200070259024b0245022c010a00aa0061001b00080250024601590148008d0085004a0021001b00090244023a0197015e0159012c0085007d00140009026a0254024a019c0197012c00c700190014000c000a025402460221019f00e900cd0039000a000802520228019d015c00e100a30068003700210013000a000b0252024c024602270198015c00c2007400060009025302500196010700e900c1004300020008
def p22_6 : List (List ℕ) := unbox8 25 0x25e025a0255024b023c012600d900c7009f0088000a025a025502440232019000f200d6009100870009026a025e025a02440235023201960148006d00090254019f019c00ef00ca00ab0073006a0008025e023b0226015e015100880083007e007d0063000a02440235019f015100c00082005d0007025a024b02340226019c0199019100d600440009019d0191015300dd00d3008700700040003b00090269024b02450228015300cc004d003a000802440196019100e100c800c000bd00380008024b019f019800e000dc00bc00a90092007e0037000a025a02440191013b007c005600450037000802680258019000e000d000ab00a50057003600090245022500820075006a0038002e0007025e025001980197012c0119007a00350033002c000a025a0257019e00ef00e100ca0088005300440028000a025e02500235019100fd009d008c006c006a0027000a0254023b022a019100e0005c004a00230008026a024a023c0227019600c9008300190014000902680254019300cd00c200a50091008600530011000a025a0244023b00ef00d6005d003800350011000902450191015f015c00ee002a001500100008024a02450232015000ee007a00530025000d00090245023c022a0224019e015000920066000c0009025702290198015e00cb00a9008c005c00040009
def p22_7 : List (List ℕ) := unbox8 24 0x2540253024d0240023102240190014a0008024c02440241010800e900e300e100c10008026d0250024d024602340190008d0007025e025a0245024100fc00c600a300880008024e024c024a0224022100a000840007024c024102400197019000d30085007f0008024b02400231019f01970191015600d20044000902470245024000c3006c003d0006025e0250022c00d100c700c00084003a000802550244019a00e300cb0096006d003700080252024c0241022f019000e5003d002d00080250024e0245023e019b00e800cb002c000802540247022b0220019f00e50096002c002a00090245022f02280224019d015300d500470029000902540235015d015300a2007d005d0044003a0027000a025a0250019300d600c200c1008c007c003c0026000a024f0240022901970192015c0025002400080241023f02280196019300d4003c002500240009025a024d024c0245024000d1001e00070253024c02470240019c00c60044001e00080268025002470244005d003c00160007024f024d024a019100eb0051003b001200080250024e02440235010900930032002900110009024f024e0247024600a600460032000d0008
def p22_8 : List (List ℕ) := unbox8 25 0x24e024d02470246024000e0007b007a0008025e0245024000eb00ad0087006600620008026d025e0257024e0226015e00870071005f0009024c0240019f00f900e400b3007900590008024e02470197015600bd00ba0092007800580009026d024e0245024000c200ac006700580008024502370220019c00b60086004700070257024d02460240019c00df0061004400080252023201920191008c00880040003e00080252024e024d019e015200e40078003d0008024502370232019300ad008d007d0055003d0009024e024600e80083006c00660061003800370009024f024a015200e800e400e300a20033000802460245023c022c00ee00dc0083005d00320009024c0247022900d600cc00b0008800830040002f000a0254024e0247022c0199019201590066002a00090259015800e800c400ad0075006c0060002800090252024f022400c200a00051004700280008025e025a0245023001970159006b00250008024c0245019e0199013b00c8001b0007026d024502300229019c00e40085006c0059001b000a0240023e022e0191010800ee00eb0083004a001b000a024c023d0232019300c2008c00190007023d022901c400ee00e000c2007d006700060009024d0247024000c5007d0059004a003a00020009
def p22_9 : List (List ℕ) := unbox8 26 0x2580250024d024c02440228019e00880008024b0244024101970097009500870007024d024c02410240015300e100c300710008026d0258024d024c01980197010700650008024f022902200082007f00730071006000080240023f019600c500b7006a005c005700080255024f024b023200e2007d0054000702590255025002400229015f00a3004f0008025e024702460244024000bc009f004c000802550250024e022e0228019d00e100b4008700640041000b0259024d024000d300c100b9007e00400008024d0240023700da009200590058003e0008024f02470246023d015800eb003d003a0008024f0244022a00c0007e00720064003800080258024c02410220019e0056002f0007026802440229022700f100cf006a002b0008024f02350228022000ef00e1003a002b000802580241023a0234023202200199009d007500580026000b024e024d0241019d00e500e1008400210008024f0244024100c300ad007b0059002100080269024d02470240005700210006024c02460229022700870070006a004e002100090259024d02460199008c00730028001b00080269025302440191002f0029001900110008024c0246024100e100ab002c0018000800080247019d00f300ae00a70089002f002b00260003000a
def p22_10 : List (List ℕ) := unbox8 27 0x24e02450240022c019c011800e80007024e0240022e022b0227011800ef00df0008024f02410225019d019b019a00d000b100080259025202500240019d015c00a2009f008e00090245024002240199015900a300a100830008025902500241024000e80078004200070252024b022f015100ef00e300b00064004200090259024a0244019a015c00eb00ac00380008024a0244019b00cd003f003900370007024f0225019b0151010800f900e800e300360009025002410240022c022a007a006000350008025802440241015100fc00f900b60083002c000902450240022c008600560038002c00070225015d0153010700e900a400790074004c0039002b000b02450241022d0225008e007d00290007026d0269019b00ef00e80083002d00290008024e0232022d0225008700830057002d00280009024e02450240019d00d90044002b00280008026a0259024f0245010a00e800850023000802690250019800e000cc00c40086007d007c003c00370023000c0269024e024a0241015300e900e200220008025302500245022b019d00e8009e00350022000902680258025200c4008f00550047002c00280022000a024f02440241014800ad004d002e001b00140009024f0245024000ee00e90085003c001200080269025302440191002f00290019001100080244023f00e9009a00780074002c00100008
def p22_11 : List (List ℕ) := unbox8 28 0x25e024a02470244022f0226019d0007025a024e0240022f02200199015900ee0008024e024a0230019e00e000ae00ad0007025902450237022b0221015d0158008f0008025a0245023702340221012c00d3008f0008025e025a024f02460235022d0226019700e2008d000a0244019f019800ee00e5008f008d00070252024e024b024a0247022001930084000802540252024e0240022e02260193015c008e0084000a02580254024502350150010100d1007f0008024e02470241024001990087007b007a0008025e0245024000ef00eb00ad008700620008024e024b00ef00e300c900b600ab008f005400090255024e0235022d0152012900e1007800630050000a0246022701990193019200e100ad00450008025a0244022f019c0198019200b600920087007e00640045000c025902550246019e019d00e500c800ab00430009024b022a0197015000e500d200b1008e004200090258024e02470246015800ae006200420008024702440240023d0225007b003f00070247024502400226015800e00066003e000802460245022c0224019800860063002f00080257022e0220019e0158008500780045002d0009025302410221019f019c00d000850060002c0009025e0247022d022a022000e500cf00b000530029000a0247023c0236019601520094007f00280008025e0259024a02450241022f00630028000802550253024b01560150012d00e3003e00110009
def p22_12 : List (List ℕ) := unbox8 23 0x24f024a023a0235010900fb00da00d400a80009024f024d024c0234019c008a0089000702570247023f022c015801510071006c000802470246023d0220013b00ba00af007b0072006d0065000b024d024c02470224015800d800d200ac005f000902590242019a0192015a00eb00de008e0071005a000a024f024200ac00a0009b0066005a0007024d024502370192015b00e600c60098005400090244023e023a0232015c015900dc0088004b0009024d022b02290221015500f300d700d200810043000a0257024a02440236019c015800ea004000080246024401580089006c005b00380007025402340228015c00f100cc009d0086003c0035000a02460245022001940154014800700033000802590242023f022100e300e2005c003300080268022e0158012d00e700da00ad0080006300340032000b0257022300fc00df00d600800042002f002d0020000a026a0253022b019c008e00820078004300380019000a02570223019f00d8008a00890081007f004b00420015000b024d024a0246024200c5007b006c00110008024c02450221019700eb0089004700110008024f024e024a0247024600e6000c0007026802540253024201c400f2005300030008
def p22_13 : List (List ℕ) := unbox8 24 0x2550247024302400151010900da0007024c0244024300ed00ec00e300c600c100870073000a02470245015900ae0095007b0073006d000802690243024000dc00da008e007900630008024d024702400233022a0057004a0007024c024a0244024200ef00760071006600420009024b0242019900ec00ea00c90040003b00080258024f024702430228006500380007024d024c024b022c00cd00c900a6004e003800090250019e0195012500d300cd00ae009900930035000a025e02470244024000ed00300006024702440240019500ad0062002e0007024c0247024300ec008900820052002c00080253024b0245022e0227019d00b7003d002a0009026d0268022c0190015900990092008a00460029000a0244019f015b015100ef00e400db00260008024b02450244022a02280196019300c600890024000a0258024f02430229019b015b0033002400080255019700ef00ed00dd00c5007b007600290024000a0253024c02480247024201950086006a002100090250022600820070004e0038002f002a00210009025e024f024c0197019100e200d200790016000902480245024200fd00cf00c50057004e001600090257024f024c0243024202400029000a0008
def p22_14 : List (List ℕ) := unbox8 24 0x24b024702450242019a00d300060249024602430192015d01590082000702680250024d02420198019000d00099008a0072000a024f024e02460243023b022c0071006e0008024e02450242009a0099007f00660007024b02460241015900f40086007b005d0008026d024b02470242019800be0087004f00080249024402400238019001580126004b000802430240023a022c019b0198015d0087002f0009025a025302470244024000b70054002d0008024c02490244023a015400f400f3002b0008024502420241023901c4015800270007024b02480247024200a0008e005a00270008026d024e02440243005400270006025502470238010800fb00f2002f002600080252024f024d0243014a0087005a002400080254024300f900be00b600a900a00093007f0023000a02690247024000570054002300060240023f01c4015c00de00d1007a00210008024e02470245024001b9015400200007024f024d024a023000f400860053000d00080259024602450242006f002d000c0007024702430240023801070082002a00090008025a0255024501010073005d0024002100090008000a
def p22_15 : List (List ℕ) := unbox8 25 0x26a024c0245024402430239022601c4000802570254024f024c0242022c0229015d0008024d024502400194015d015b015800ee0008026d024c024202390197014800ee0007025e024f024b0234022d022a019200ea0008025802430238015800e600e500c600c400a00009025e0258024e02440243015800fb009b0008026d024e02450240023900ef008b0007024c0240023a022d022b022700e6008a000802530250024b02450242022e019300890008024a0244024302420233019a00eb0088000802550240023e02260222015a015800870008025a024c024b024a0238013b00b8008000080255024d024b0220019b019600e500a100730009024e0241022a019a015b00eb00c4004f000802690250024e0240022b0152014800350008024a02400231019e0155010a0081005a003400090245019e0199014800ee009a008800250008024f024b024400e4008a0081005a002400080268024d02420192015800e60021000702540244022d022100ef00da00190007026d02580245024002290198015d00ef00050009025a024202210199019400ea00de00dd000500090257022e019b015a015800fa00e700c70004000902550252024d02450243015c0126007600000009
def p22_16 : List (List ℕ) := unbox8 25 0x25802570241022500ea0097000602460241019700fd00ec00e600850007024e024c0155014a00ef00890080005e00080255024e0249022d015800910086005500080252024e024600e000b3009d005e00510008024b0249015200ec009d0054004c0007024c0244023c015d00e60088006500470008024b0244019f0198010a004b00450041000802460243012900ea00e100880080003a0008024e0243023900d400b3009c005700300008024b0243015c00f100e2009700430030000802440243006a0062004a0046002c0007024e024b0220008a006a004c004a002400080252019501260080006800530050003a002c0021000a024102310150009e008e008a0085005d001b0009024c02490227009a008d006900480018000802490241015e00e700c3009a0056003800170009015b015a015700ed00e8008a0088006200530015000a024e0243015c00ed00cc0087002b0014000802440197015f00ef00e5008e0052003500130009025a0255024c015200d100890085000a000802520227022200e500dc00c9001c0008000802690250022f00e800d100c400b100ac00a30061005f0005000c024c02410233014800f2005800570002000802520197015a00db00c900810064002100020009
def p22_17 : List (List ℕ) := unbox8 25 0x25a024b0249024402400238022301560008024c0241019700fa00b200a80006024c02480238022000b50083007f007c00080254023000f100ea00c900c10098008d007e0077000a02490240023a023300a900a0009c009a00950093007f0076000c02480240022e019f015e00f9008f007700710009025a02490244019900ca007e005f000702520157014800e400e200e000890086005e00090257024b024300e2008f00890081007e007b0056000a0248024302400198015c014800f90083004e000902540154011800ed0089007d00790077004d0009023a02340232022e0225015700b400b000920046000a0248015800f600ea00c800b8005d0051003b0009024c024b0249019200e5008d003300070250019f019000f6007900740073003b00340032000a024b02440240023e01590085003f002e0008024c0248024300e3008d0086005d0023000802690234019000a80089007e0071004e00330023000a025a019f015c00e600b5007c00760048003a0021000a02440243024100e500e400c0001f00070257024c0244022b00ee0086005f001f00080269024c024100e200c0007f007500170008024b0244024100ec00e600c2002300160008025902430240015600e80046000a00070269023b019a00e000ca00c0008f007c0071002b00260005000c
def p22_18 : List (List ℕ) := unbox8 25 0x24a02460238023602320222019d01520008025a0259024c0242023a01940155015000e700e1000a025502440243019a0159015300e6008f00080257025402430242024100dc008d000702550242024002390220019f008d008b00080246023c015900ed00eb00e0008f008d008b00090259024a024402280220019a0194015c00eb0088000a02550246024402400231022e008f008400080259025502490240015600ec00e2008200080269025702480240015900f90081000702540249022b019d015500e300db00c000a4006e000a025502460243023600ee00dc00bd0084006e00090244022b02250199010800820074006d00080250022a01560153013b00e500e10071006c000902420241019000e300a6008400360007025402440222019f00ee0069005a00330008024a0157015300ec00e400e0008a005900310009024902460243019f015e00ed00e900db00860023000a0242023b0191015900e700de00c2008400230009025a0258024c024000fc008f004b0023000802490248024602430241015f00e500750074001e000a02440234022700e600a10081005d001e0008024c0246019900ee009d0086001a000702480238019d019000eb00830030001a000802430240023a0227015c00c20076003400070009
def p22_19 : List (List ℕ) := unbox8 25 0x25a024b02480245024402290223019f000802520249024602400229019d01970194015500090255024e024902480240019200e900e6000802550253024f024b0246019f0193015600e1000902480246022d0224019400d9008d0007024b02450231022c0195019400e000890008024f024802470244023c0196015a00850008024702450240015d011900ee00a2008500840009025502540249024702390229019e00e800820009025e02440193013b00ee00c2008c00820008025e024e024a0247022301920081000702680252024e02450238019e015a00c600800009024a02480241023d00e700c70082007400080269025e025302230197015700e800c500730009025502520249024401b9015c015500be007100090247019501540126012500ef008800710008024e024b02460241022801930084006a00080269024b0244024100ec00e000dc0081005b0009024e024b00e900e70088007100490007024e0230019d019401190080007100490008026902490245022801c4019f00ec008a003200090252024a0241023100d900c4008500840021000902470244022c022200c60081006a00210008024f024a0246022d0221019c0197004d002000090269024b024802400236019f0033001c0008
def pack22 : List (List (List ℕ)) := [p22_0, p22_1, p22_2, p22_3, p22_4, p22_5, p22_6, p22_7, p22_8, p22_9, p22_10, p22_11, p22_12, p22_13, p22_14, p22_15, p22_16, p22_17, p22_18, p22_19]
theorem length22 : pack22.length = reps2.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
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

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_10 : part kit data 3 0 0 [5, 10, 80, 160] (win p43_0 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=10) (by decide +kernel) block4300_0_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_9 : part kit data 3 0 0 [5, 24, 96, 258] (win p43_1 0 9) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[5, 24, 96, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=9) (by decide +kernel) block4300_1_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[5, 24, 96, 258]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_9 : part kit data 3 0 0 [5, 24, 160, 258] (win p43_2 0 9) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=9) (by decide +kernel) block4300_2_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4300_2
theorem block4300_3_0_10 : part kit data 3 0 0 [9, 18, 36, 192] (win p43_3 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_3 : [[9, 18, 36, 192]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_3) (n:=10) (by decide +kernel) block4300_3_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 3 1 = [[9, 18, 36, 192]] by decide +kernel]
  exact head4300_3
theorem block4300_4_0_9 : part kit data 3 0 0 [9, 20, 66, 160] (win p43_4 0 9) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_4 : [[9, 20, 66, 160]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_4) (n:=9) (by decide +kernel) block4300_4_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 4 1 = [[9, 20, 66, 160]] by decide +kernel]
  exact head4300_4
theorem block4300_5_0_10 : part kit data 3 0 0 [9, 20, 96, 258] (win p43_5 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_5 : [[9, 20, 96, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_5) (n:=10) (by decide +kernel) block4300_5_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 5 1 = [[9, 20, 96, 258]] by decide +kernel]
  exact head4300_5
theorem block4300_6_0_10 : part kit data 3 0 0 [9, 20, 160, 258] (win p43_6 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_6 : [[9, 20, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_6) (n:=10) (by decide +kernel) block4300_6_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 6 1 = [[9, 20, 160, 258]] by decide +kernel]
  exact head4300_6
theorem block4300_7_0_10 : part kit data 3 0 0 [9, 20, 192, 258] (win p43_7 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_7 : [[9, 20, 192, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_7) (n:=10) (by decide +kernel) block4300_7_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 7 1 = [[9, 20, 192, 258]] by decide +kernel]
  exact head4300_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_8_0_11 : part kit data 3 0 0 [9, 68, 144, 258] (win p43_8 0 11) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_8 : [[9, 68, 144, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_8) (n:=11) (by decide +kernel) block4300_8_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 8 1 = [[9, 68, 144, 258]] by decide +kernel]
  exact head4300_8
theorem block4300_9_0_11 : part kit data 3 0 0 [9, 80, 160, 258] (win p43_9 0 11) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_9 : [[9, 80, 160, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_9) (n:=11) (by decide +kernel) block4300_9_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 9 1 = [[9, 80, 160, 258]] by decide +kernel]
  exact head4300_9
theorem block4300_10_0_10 : part kit data 3 0 0 [12, 80, 160, 257] (win p43_10 0 10) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_10 : [[12, 80, 160, 257]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_10) (n:=10) (by decide +kernel) block4300_10_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 10 1 = [[12, 80, 160, 257]] by decide +kernel]
  exact head4300_10

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4300Join_0_2 : (win reps4 0 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head4300_0Unit head4300_1Unit
theorem book4300Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4300_3Unit head4300_4Unit
theorem book4300Join_2_5 : (win reps4 2 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=2) (n:=1) (m:=2) head4300_2Unit book4300Join_3_5
theorem book4300Join_0_5 : (win reps4 0 5).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=2) (m:=3) book4300Join_0_2 book4300Join_2_5
theorem book4300Join_6_8 : (win reps4 6 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head4300_6Unit head4300_7Unit
theorem book4300Join_5_8 : (win reps4 5 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head4300_5Unit book4300Join_6_8
theorem book4300Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4300_9Unit head4300_10Unit
theorem book4300Join_8_11 : (win reps4 8 3).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head4300_8Unit book4300Join_9_11
theorem book4300Join_5_11 : (win reps4 5 6).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book4300Join_5_8 book4300Join_8_11
theorem book4300Join_0_11 : (win reps4 0 11).all (rowCheck kit data bundle 4 3 0 0) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book4300Join_0_5 book4300Join_5_11
theorem book4300 : (kit.heads 4).all (rowCheck kit data bundle 4 3 0 0) = true :=
  endAll (xs:=reps4) (n:=11) (by decide +kernel) book4300Join_0_11

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_0_0_9 : part kit data 2 1 0 [5, 10, 80, 160] (win p42_0 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_0 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_0) (n:=9) (by decide +kernel) block4210_0_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 0 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4210_0
theorem block4210_1_0_10 : part kit data 2 1 0 [5, 24, 96, 258] (win p42_1 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_1 : [[5, 24, 96, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_1) (n:=10) (by decide +kernel) block4210_1_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 1 1 = [[5, 24, 96, 258]] by decide +kernel]
  exact head4210_1
theorem block4210_2_0_10 : part kit data 2 1 0 [5, 24, 160, 258] (win p42_2 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_2 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_2) (n:=10) (by decide +kernel) block4210_2_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 2 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4210_2
theorem block4210_3_0_10 : part kit data 2 1 0 [9, 18, 36, 192] (win p42_3 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_3 : [[9, 18, 36, 192]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_3) (n:=10) (by decide +kernel) block4210_3_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 3 1 = [[9, 18, 36, 192]] by decide +kernel]
  exact head4210_3
theorem block4210_4_0_11 : part kit data 2 1 0 [9, 20, 66, 160] (win p42_4 0 11) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_4 : [[9, 20, 66, 160]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_4) (n:=11) (by decide +kernel) block4210_4_0_11) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 4 1 = [[9, 20, 66, 160]] by decide +kernel]
  exact head4210_4
theorem block4210_5_0_10 : part kit data 2 1 0 [9, 20, 96, 258] (win p42_5 0 10) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_5 : [[9, 20, 96, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_5) (n:=10) (by decide +kernel) block4210_5_0_10) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 5 1 = [[9, 20, 96, 258]] by decide +kernel]
  exact head4210_5
theorem block4210_6_0_9 : part kit data 2 1 0 [9, 20, 160, 258] (win p42_6 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_6 : [[9, 20, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_6) (n:=9) (by decide +kernel) block4210_6_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 6 1 = [[9, 20, 160, 258]] by decide +kernel]
  exact head4210_6
theorem block4210_7_0_9 : part kit data 2 1 0 [9, 20, 192, 258] (win p42_7 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_7 : [[9, 20, 192, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_7) (n:=9) (by decide +kernel) block4210_7_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 7 1 = [[9, 20, 192, 258]] by decide +kernel]
  exact head4210_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4210_8_0_12 : part kit data 2 1 0 [9, 68, 144, 258] (win p42_8 0 12) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_8 : [[9, 68, 144, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_8) (n:=12) (by decide +kernel) block4210_8_0_12) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 8 1 = [[9, 68, 144, 258]] by decide +kernel]
  exact head4210_8
theorem block4210_9_0_9 : part kit data 2 1 0 [9, 80, 160, 258] (win p42_9 0 9) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_9 : [[9, 80, 160, 258]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_9) (n:=9) (by decide +kernel) block4210_9_0_9) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 9 1 = [[9, 80, 160, 258]] by decide +kernel]
  exact head4210_9
theorem block4210_10_0_8 : part kit data 2 1 0 [12, 80, 160, 257] (win p42_10 0 8) 23384026197294446691258957323460528314494920687615 = true := 
  quick_part3 qset qplek qlen2 qlen1 qlen0 qtab2 qtab1 qtab0 (by decide +kernel)
theorem head4210_10 : [[12, 80, 160, 257]].all (rowCheck kit data bundle 4 2 1 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p42_10) (n:=8) (by decide +kernel) block4210_10_0_8) (by decide +kernel) (quick_full qlen2 (by decide +kernel))
theorem head4210_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 2 1 0) = true := by
  rw [show win reps4 10 1 = [[12, 80, 160, 257]] by decide +kernel]
  exact head4210_10

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4210Join_0_2 : (win reps4 0 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head4210_0Unit head4210_1Unit
theorem book4210Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4210_3Unit head4210_4Unit
theorem book4210Join_2_5 : (win reps4 2 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=2) (n:=1) (m:=2) head4210_2Unit book4210Join_3_5
theorem book4210Join_0_5 : (win reps4 0 5).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=2) (m:=3) book4210Join_0_2 book4210Join_2_5
theorem book4210Join_6_8 : (win reps4 6 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head4210_6Unit head4210_7Unit
theorem book4210Join_5_8 : (win reps4 5 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head4210_5Unit book4210Join_6_8
theorem book4210Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4210_9Unit head4210_10Unit
theorem book4210Join_8_11 : (win reps4 8 3).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head4210_8Unit book4210Join_9_11
theorem book4210Join_5_11 : (win reps4 5 6).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book4210Join_5_8 book4210Join_8_11
theorem book4210Join_0_11 : (win reps4 0 11).all (rowCheck kit data bundle 4 2 1 0) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book4210Join_0_5 book4210Join_5_11
theorem book4210 : (kit.heads 4).all (rowCheck kit data bundle 4 2 1 0) = true :=
  endAll (xs:=reps4) (n:=11) (by decide +kernel) book4210Join_0_11

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_0_0_4 : part kit data 1 1 1 [5, 10, 80, 160] (win p41_0 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_0 : [[5, 10, 80, 160]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_0) (n:=4) (by decide +kernel) block4111_0_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 0 1 = [[5, 10, 80, 160]] by decide +kernel]
  exact head4111_0
theorem block4111_1_0_5 : part kit data 1 1 1 [5, 24, 96, 258] (win p41_1 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_1 : [[5, 24, 96, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_1) (n:=5) (by decide +kernel) block4111_1_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 1 1 = [[5, 24, 96, 258]] by decide +kernel]
  exact head4111_1
theorem block4111_2_0_5 : part kit data 1 1 1 [5, 24, 160, 258] (win p41_2 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_2 : [[5, 24, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_2) (n:=5) (by decide +kernel) block4111_2_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 2 1 = [[5, 24, 160, 258]] by decide +kernel]
  exact head4111_2
theorem block4111_3_0_4 : part kit data 1 1 1 [9, 18, 36, 192] (win p41_3 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_3 : [[9, 18, 36, 192]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_3) (n:=4) (by decide +kernel) block4111_3_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 3 1 = [[9, 18, 36, 192]] by decide +kernel]
  exact head4111_3
theorem block4111_4_0_5 : part kit data 1 1 1 [9, 20, 66, 160] (win p41_4 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_4 : [[9, 20, 66, 160]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_4) (n:=5) (by decide +kernel) block4111_4_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 4 1 = [[9, 20, 66, 160]] by decide +kernel]
  exact head4111_4
theorem block4111_5_0_3 : part kit data 1 1 1 [9, 20, 96, 258] (win p41_5 0 3) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_5 : [[9, 20, 96, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_5) (n:=3) (by decide +kernel) block4111_5_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 5 1 = [[9, 20, 96, 258]] by decide +kernel]
  exact head4111_5
theorem block4111_6_0_4 : part kit data 1 1 1 [9, 20, 160, 258] (win p41_6 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_6 : [[9, 20, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_6) (n:=4) (by decide +kernel) block4111_6_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 6 1 = [[9, 20, 160, 258]] by decide +kernel]
  exact head4111_6
theorem block4111_7_0_4 : part kit data 1 1 1 [9, 20, 192, 258] (win p41_7 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_7 : [[9, 20, 192, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_7) (n:=4) (by decide +kernel) block4111_7_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 7 1 = [[9, 20, 192, 258]] by decide +kernel]
  exact head4111_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4111_8_0_3 : part kit data 1 1 1 [9, 68, 144, 258] (win p41_8 0 3) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_8 : [[9, 68, 144, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_8) (n:=3) (by decide +kernel) block4111_8_0_3) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 8 1 = [[9, 68, 144, 258]] by decide +kernel]
  exact head4111_8
theorem block4111_9_0_4 : part kit data 1 1 1 [9, 80, 160, 258] (win p41_9 0 4) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_9 : [[9, 80, 160, 258]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_9) (n:=4) (by decide +kernel) block4111_9_0_4) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 9 1 = [[9, 80, 160, 258]] by decide +kernel]
  exact head4111_9
theorem block4111_10_0_5 : part kit data 1 1 1 [12, 80, 160, 257] (win p41_10 0 5) 16777215 = true := 
  quick_part3 qset qplek qlen1 qlen1 qlen1 qtab1 qtab1 qtab1 (by decide +kernel)
theorem head4111_10 : [[12, 80, 160, 257]].all (rowCheck kit data bundle 4 1 1 1) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p41_10) (n:=5) (by decide +kernel) block4111_10_0_5) (by decide +kernel) (quick_full qlen1 (by decide +kernel))
theorem head4111_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 1 1 1) = true := by
  rw [show win reps4 10 1 = [[12, 80, 160, 257]] by decide +kernel]
  exact head4111_10

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem book4111Join_0_2 : (win reps4 0 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=1) (m:=1) head4111_0Unit head4111_1Unit
theorem book4111Join_3_5 : (win reps4 3 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=3) (n:=1) (m:=1) head4111_3Unit head4111_4Unit
theorem book4111Join_2_5 : (win reps4 2 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=2) (n:=1) (m:=2) head4111_2Unit book4111Join_3_5
theorem book4111Join_0_5 : (win reps4 0 5).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=2) (m:=3) book4111Join_0_2 book4111Join_2_5
theorem book4111Join_6_8 : (win reps4 6 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=6) (n:=1) (m:=1) head4111_6Unit head4111_7Unit
theorem book4111Join_5_8 : (win reps4 5 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=5) (n:=1) (m:=2) head4111_5Unit book4111Join_6_8
theorem book4111Join_9_11 : (win reps4 9 2).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=9) (n:=1) (m:=1) head4111_9Unit head4111_10Unit
theorem book4111Join_8_11 : (win reps4 8 3).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=8) (n:=1) (m:=2) head4111_8Unit book4111Join_9_11
theorem book4111Join_5_11 : (win reps4 5 6).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=5) (n:=3) (m:=3) book4111Join_5_8 book4111Join_8_11
theorem book4111Join_0_11 : (win reps4 0 11).all (rowCheck kit data bundle 4 1 1 1) = true :=
  splitAll (i:=0) (n:=5) (m:=6) book4111Join_0_5 book4111Join_5_11
theorem book4111 : (kit.heads 4).all (rowCheck kit data bundle 4 1 1 1) = true :=
  endAll (xs:=reps4) (n:=11) (by decide +kernel) book4111Join_0_11

end EFL13M33Three.QuadNine.OddFour.Tables.Y6

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y6
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block3310_0_0_24 : part kit data 3 1 0 [5, 10, 80] (win p33_0 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_0 : [[5, 10, 80]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_0) (n:=24) (by decide +kernel) block3310_0_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_0Unit : (win reps3 0 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 0 1 = [[5, 10, 80]] by decide +kernel]
  exact head3310_0
theorem block3310_1_0_25 : part kit data 3 1 0 [5, 10, 144] (win p33_1 0 25) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_1 : [[5, 10, 144]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_1) (n:=25) (by decide +kernel) block3310_1_0_25) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_1Unit : (win reps3 1 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 1 1 = [[5, 10, 144]] by decide +kernel]
  exact head3310_1
theorem block3310_2_0_28 : part kit data 3 1 0 [5, 10, 192] (win p33_2 0 28) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_2 : [[5, 10, 192]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_2) (n:=28) (by decide +kernel) block3310_2_0_28) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_2Unit : (win reps3 2 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 2 1 = [[5, 10, 192]] by decide +kernel]
  exact head3310_2
theorem block3310_3_0_18 : part kit data 3 1 0 [5, 24, 96] (win p33_3 0 18) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_3 : [[5, 24, 96]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_3) (n:=18) (by decide +kernel) block3310_3_0_18) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_3Unit : (win reps3 3 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 3 1 = [[5, 24, 96]] by decide +kernel]
  exact head3310_3
theorem block3310_4_0_22 : part kit data 3 1 0 [5, 24, 160] (win p33_4 0 22) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_4 : [[5, 24, 160]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_4) (n:=22) (by decide +kernel) block3310_4_0_22) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_4Unit : (win reps3 4 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 4 1 = [[5, 24, 160]] by decide +kernel]
  exact head3310_4
theorem block3310_5_0_21 : part kit data 3 1 0 [5, 24, 258] (win p33_5 0 21) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_5 : [[5, 24, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_5) (n:=21) (by decide +kernel) block3310_5_0_21) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_5Unit : (win reps3 5 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 5 1 = [[5, 24, 258]] by decide +kernel]
  exact head3310_5
theorem block3310_6_0_24 : part kit data 3 1 0 [5, 136, 258] (win p33_6 0 24) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_6 : [[5, 136, 258]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_6) (n:=24) (by decide +kernel) block3310_6_0_24) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_6Unit : (win reps3 6 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 6 1 = [[5, 136, 258]] by decide +kernel]
  exact head3310_6
theorem block3310_7_0_20 : part kit data 3 1 0 [9, 18, 36] (win p33_7 0 20) 35835915874844867368919076489095108449946327955754392558399825615420669938882575126094039892345713852415 = true := 
  quick_part3 qset qplek qlen3 qlen1 qlen0 qtab3 qtab1 qtab0 (by decide +kernel)
theorem head3310_7 : [[9, 18, 36]].all (rowCheck kit data bundle 3 3 1 0) = true :=
  finishPart (a:=3) (pack:=bundle) (endPart (gs:=p33_7) (n:=20) (by decide +kernel) block3310_7_0_20) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head3310_7Unit : (win reps3 7 1).all (rowCheck kit data bundle 3 3 1 0) = true := by
  rw [show win reps3 7 1 = [[9, 18, 36]] by decide +kernel]
  exact head3310_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y6
