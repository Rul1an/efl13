module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G2
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourShortSetY7G8
public import EFL13.M33Three.ReciprocalTwoBatchOddQuickTables
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_474_488 : Memo.valid (kit.bits 3) 474 (win data3 474 14) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_488_491 : Memo.valid (kit.bits 3) 488 (win data3 488 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_491_521 : Memo.valid (kit.bits 3) 491 (win data3 491 30) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_521_551 : Memo.valid (kit.bits 3) 521 (win data3 521 30) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_551_554 : Memo.valid (kit.bits 3) 551 (win data3 551 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_554_557 : Memo.valid (kit.bits 3) 554 (win data3 554 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_557_561 : Memo.valid (kit.bits 3) 557 (win data3 557 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_561_568 : Memo.valid (kit.bits 3) 561 (win data3 561 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_568_573 : Memo.valid (kit.bits 3) 568 (win data3 568 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_573_577 : Memo.valid (kit.bits 3) 573 (win data3 573 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_577_580 : Memo.valid (kit.bits 3) 577 (win data3 577 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_580_583 : Memo.valid (kit.bits 3) 580 (win data3 580 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_583_599 : Memo.valid (kit.bits 3) 583 (win data3 583 16) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_599_609 : Memo.valid (kit.bits 3) 599 (win data3 599 10) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_609_613 : Memo.valid (kit.bits 3) 609 (win data3 609 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_613_617 : Memo.valid (kit.bits 3) 613 (win data3 613 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_617_624 : Memo.valid (kit.bits 3) 617 (win data3 617 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_624_628 : Memo.valid (kit.bits 3) 624 (win data3 624 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_628_632 : Memo.valid (kit.bits 3) 628 (win data3 628 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_632_636 : Memo.valid (kit.bits 3) 632 (win data3 632 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_636_639 : Memo.valid (kit.bits 3) 636 (win data3 636 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_639_645 : Memo.valid (kit.bits 3) 639 (win data3 639 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_645_648 : Memo.valid (kit.bits 3) 645 (win data3 645 3) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 648 := by decide +kernel
theorem fact3Join_3_9 : Memo.valid (kit.bits 3) 3 (win data3 3 6) = true :=
  splitFact (i:=3) (n:=3) (m:=3) fact3_3_6 fact3_6_9 (by rw [fact3Length]; decide)
theorem fact3Join_0_9 : Memo.valid (kit.bits 3) 0 (win data3 0 9) = true :=
  splitFact (i:=0) (n:=3) (m:=6) fact3_0_3 fact3Join_3_9 (by rw [fact3Length]; decide)
theorem fact3Join_9_15 : Memo.valid (kit.bits 3) 9 (win data3 9 6) = true :=
  splitFact (i:=9) (n:=3) (m:=3) fact3_9_12 fact3_12_15 (by rw [fact3Length]; decide)
theorem fact3Join_15_21 : Memo.valid (kit.bits 3) 15 (win data3 15 6) = true :=
  splitFact (i:=15) (n:=3) (m:=3) fact3_15_18 fact3_18_21 (by rw [fact3Length]; decide)
theorem fact3Join_9_21 : Memo.valid (kit.bits 3) 9 (win data3 9 12) = true :=
  splitFact (i:=9) (n:=6) (m:=6) fact3Join_9_15 fact3Join_15_21 (by rw [fact3Length]; decide)
theorem fact3Join_0_21 : Memo.valid (kit.bits 3) 0 (win data3 0 21) = true :=
  splitFact (i:=0) (n:=9) (m:=12) fact3Join_0_9 fact3Join_9_21 (by rw [fact3Length]; decide)
theorem fact3Join_21_34 : Memo.valid (kit.bits 3) 21 (win data3 21 13) = true :=
  splitFact (i:=21) (n:=8) (m:=5) fact3_21_29 fact3_29_34 (by rw [fact3Length]; decide)
theorem fact3Join_34_40 : Memo.valid (kit.bits 3) 34 (win data3 34 6) = true :=
  splitFact (i:=34) (n:=3) (m:=3) fact3_34_37 fact3_37_40 (by rw [fact3Length]; decide)
theorem fact3Join_21_40 : Memo.valid (kit.bits 3) 21 (win data3 21 19) = true :=
  splitFact (i:=21) (n:=13) (m:=6) fact3Join_21_34 fact3Join_34_40 (by rw [fact3Length]; decide)
theorem fact3Join_40_51 : Memo.valid (kit.bits 3) 40 (win data3 40 11) = true :=
  splitFact (i:=40) (n:=7) (m:=4) fact3_40_47 fact3_47_51 (by rw [fact3Length]; decide)
theorem fact3Join_51_59 : Memo.valid (kit.bits 3) 51 (win data3 51 8) = true :=
  splitFact (i:=51) (n:=5) (m:=3) fact3_51_56 fact3_56_59 (by rw [fact3Length]; decide)
theorem fact3Join_40_59 : Memo.valid (kit.bits 3) 40 (win data3 40 19) = true :=
  splitFact (i:=40) (n:=11) (m:=8) fact3Join_40_51 fact3Join_51_59 (by rw [fact3Length]; decide)
theorem fact3Join_21_59 : Memo.valid (kit.bits 3) 21 (win data3 21 38) = true :=
  splitFact (i:=21) (n:=19) (m:=19) fact3Join_21_40 fact3Join_40_59 (by rw [fact3Length]; decide)
theorem fact3Join_0_59 : Memo.valid (kit.bits 3) 0 (win data3 0 59) = true :=
  splitFact (i:=0) (n:=21) (m:=38) fact3Join_0_21 fact3Join_21_59 (by rw [fact3Length]; decide)
theorem fact3Join_59_65 : Memo.valid (kit.bits 3) 59 (win data3 59 6) = true :=
  splitFact (i:=59) (n:=3) (m:=3) fact3_59_62 fact3_62_65 (by rw [fact3Length]; decide)
theorem fact3Join_65_71 : Memo.valid (kit.bits 3) 65 (win data3 65 6) = true :=
  splitFact (i:=65) (n:=3) (m:=3) fact3_65_68 fact3_68_71 (by rw [fact3Length]; decide)
theorem fact3Join_59_71 : Memo.valid (kit.bits 3) 59 (win data3 59 12) = true :=
  splitFact (i:=59) (n:=6) (m:=6) fact3Join_59_65 fact3Join_65_71 (by rw [fact3Length]; decide)
theorem fact3Join_71_77 : Memo.valid (kit.bits 3) 71 (win data3 71 6) = true :=
  splitFact (i:=71) (n:=3) (m:=3) fact3_71_74 fact3_74_77 (by rw [fact3Length]; decide)
theorem fact3Join_77_83 : Memo.valid (kit.bits 3) 77 (win data3 77 6) = true :=
  splitFact (i:=77) (n:=3) (m:=3) fact3_77_80 fact3_80_83 (by rw [fact3Length]; decide)
theorem fact3Join_71_83 : Memo.valid (kit.bits 3) 71 (win data3 71 12) = true :=
  splitFact (i:=71) (n:=6) (m:=6) fact3Join_71_77 fact3Join_77_83 (by rw [fact3Length]; decide)
theorem fact3Join_59_83 : Memo.valid (kit.bits 3) 59 (win data3 59 24) = true :=
  splitFact (i:=59) (n:=12) (m:=12) fact3Join_59_71 fact3Join_71_83 (by rw [fact3Length]; decide)
theorem fact3Join_83_89 : Memo.valid (kit.bits 3) 83 (win data3 83 6) = true :=
  splitFact (i:=83) (n:=3) (m:=3) fact3_83_86 fact3_86_89 (by rw [fact3Length]; decide)
theorem fact3Join_89_95 : Memo.valid (kit.bits 3) 89 (win data3 89 6) = true :=
  splitFact (i:=89) (n:=3) (m:=3) fact3_89_92 fact3_92_95 (by rw [fact3Length]; decide)
theorem fact3Join_83_95 : Memo.valid (kit.bits 3) 83 (win data3 83 12) = true :=
  splitFact (i:=83) (n:=6) (m:=6) fact3Join_83_89 fact3Join_89_95 (by rw [fact3Length]; decide)
theorem fact3Join_95_101 : Memo.valid (kit.bits 3) 95 (win data3 95 6) = true :=
  splitFact (i:=95) (n:=3) (m:=3) fact3_95_98 fact3_98_101 (by rw [fact3Length]; decide)
theorem fact3Join_101_108 : Memo.valid (kit.bits 3) 101 (win data3 101 7) = true :=
  splitFact (i:=101) (n:=4) (m:=3) fact3_101_105 fact3_105_108 (by rw [fact3Length]; decide)
theorem fact3Join_95_108 : Memo.valid (kit.bits 3) 95 (win data3 95 13) = true :=
  splitFact (i:=95) (n:=6) (m:=7) fact3Join_95_101 fact3Join_101_108 (by rw [fact3Length]; decide)
theorem fact3Join_83_108 : Memo.valid (kit.bits 3) 83 (win data3 83 25) = true :=
  splitFact (i:=83) (n:=12) (m:=13) fact3Join_83_95 fact3Join_95_108 (by rw [fact3Length]; decide)
theorem fact3Join_59_108 : Memo.valid (kit.bits 3) 59 (win data3 59 49) = true :=
  splitFact (i:=59) (n:=24) (m:=25) fact3Join_59_83 fact3Join_83_108 (by rw [fact3Length]; decide)
theorem fact3Join_0_108 : Memo.valid (kit.bits 3) 0 (win data3 0 108) = true :=
  splitFact (i:=0) (n:=59) (m:=49) fact3Join_0_59 fact3Join_59_108 (by rw [fact3Length]; decide)
theorem fact3Join_108_114 : Memo.valid (kit.bits 3) 108 (win data3 108 6) = true :=
  splitFact (i:=108) (n:=3) (m:=3) fact3_108_111 fact3_111_114 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_114_120 : Memo.valid (kit.bits 3) 114 (win data3 114 6) = true :=
  splitFact (i:=114) (n:=3) (m:=3) fact3_114_117 fact3_117_120 (by rw [fact3Length]; decide)
theorem fact3Join_108_120 : Memo.valid (kit.bits 3) 108 (win data3 108 12) = true :=
  splitFact (i:=108) (n:=6) (m:=6) fact3Join_108_114 fact3Join_114_120 (by rw [fact3Length]; decide)
theorem fact3Join_120_126 : Memo.valid (kit.bits 3) 120 (win data3 120 6) = true :=
  splitFact (i:=120) (n:=3) (m:=3) fact3_120_123 fact3_123_126 (by rw [fact3Length]; decide)
theorem fact3Join_126_132 : Memo.valid (kit.bits 3) 126 (win data3 126 6) = true :=
  splitFact (i:=126) (n:=3) (m:=3) fact3_126_129 fact3_129_132 (by rw [fact3Length]; decide)
theorem fact3Join_120_132 : Memo.valid (kit.bits 3) 120 (win data3 120 12) = true :=
  splitFact (i:=120) (n:=6) (m:=6) fact3Join_120_126 fact3Join_126_132 (by rw [fact3Length]; decide)
theorem fact3Join_108_132 : Memo.valid (kit.bits 3) 108 (win data3 108 24) = true :=
  splitFact (i:=108) (n:=12) (m:=12) fact3Join_108_120 fact3Join_120_132 (by rw [fact3Length]; decide)
theorem fact3Join_132_138 : Memo.valid (kit.bits 3) 132 (win data3 132 6) = true :=
  splitFact (i:=132) (n:=3) (m:=3) fact3_132_135 fact3_135_138 (by rw [fact3Length]; decide)
theorem fact3Join_138_146 : Memo.valid (kit.bits 3) 138 (win data3 138 8) = true :=
  splitFact (i:=138) (n:=5) (m:=3) fact3_138_143 fact3_143_146 (by rw [fact3Length]; decide)
theorem fact3Join_132_146 : Memo.valid (kit.bits 3) 132 (win data3 132 14) = true :=
  splitFact (i:=132) (n:=6) (m:=8) fact3Join_132_138 fact3Join_138_146 (by rw [fact3Length]; decide)
theorem fact3Join_146_158 : Memo.valid (kit.bits 3) 146 (win data3 146 12) = true :=
  splitFact (i:=146) (n:=8) (m:=4) fact3_146_154 fact3_154_158 (by rw [fact3Length]; decide)
theorem fact3Join_158_164 : Memo.valid (kit.bits 3) 158 (win data3 158 6) = true :=
  splitFact (i:=158) (n:=3) (m:=3) fact3_158_161 fact3_161_164 (by rw [fact3Length]; decide)
theorem fact3Join_146_164 : Memo.valid (kit.bits 3) 146 (win data3 146 18) = true :=
  splitFact (i:=146) (n:=12) (m:=6) fact3Join_146_158 fact3Join_158_164 (by rw [fact3Length]; decide)
theorem fact3Join_132_164 : Memo.valid (kit.bits 3) 132 (win data3 132 32) = true :=
  splitFact (i:=132) (n:=14) (m:=18) fact3Join_132_146 fact3Join_146_164 (by rw [fact3Length]; decide)
theorem fact3Join_108_164 : Memo.valid (kit.bits 3) 108 (win data3 108 56) = true :=
  splitFact (i:=108) (n:=24) (m:=32) fact3Join_108_132 fact3Join_132_164 (by rw [fact3Length]; decide)
theorem fact3Join_164_171 : Memo.valid (kit.bits 3) 164 (win data3 164 7) = true :=
  splitFact (i:=164) (n:=3) (m:=4) fact3_164_167 fact3_167_171 (by rw [fact3Length]; decide)
theorem fact3Join_171_177 : Memo.valid (kit.bits 3) 171 (win data3 171 6) = true :=
  splitFact (i:=171) (n:=3) (m:=3) fact3_171_174 fact3_174_177 (by rw [fact3Length]; decide)
theorem fact3Join_164_177 : Memo.valid (kit.bits 3) 164 (win data3 164 13) = true :=
  splitFact (i:=164) (n:=7) (m:=6) fact3Join_164_171 fact3Join_171_177 (by rw [fact3Length]; decide)
theorem fact3Join_177_183 : Memo.valid (kit.bits 3) 177 (win data3 177 6) = true :=
  splitFact (i:=177) (n:=3) (m:=3) fact3_177_180 fact3_180_183 (by rw [fact3Length]; decide)
theorem fact3Join_183_189 : Memo.valid (kit.bits 3) 183 (win data3 183 6) = true :=
  splitFact (i:=183) (n:=3) (m:=3) fact3_183_186 fact3_186_189 (by rw [fact3Length]; decide)
theorem fact3Join_177_189 : Memo.valid (kit.bits 3) 177 (win data3 177 12) = true :=
  splitFact (i:=177) (n:=6) (m:=6) fact3Join_177_183 fact3Join_183_189 (by rw [fact3Length]; decide)
theorem fact3Join_164_189 : Memo.valid (kit.bits 3) 164 (win data3 164 25) = true :=
  splitFact (i:=164) (n:=13) (m:=12) fact3Join_164_177 fact3Join_177_189 (by rw [fact3Length]; decide)
theorem fact3Join_189_195 : Memo.valid (kit.bits 3) 189 (win data3 189 6) = true :=
  splitFact (i:=189) (n:=3) (m:=3) fact3_189_192 fact3_192_195 (by rw [fact3Length]; decide)
theorem fact3Join_195_201 : Memo.valid (kit.bits 3) 195 (win data3 195 6) = true :=
  splitFact (i:=195) (n:=3) (m:=3) fact3_195_198 fact3_198_201 (by rw [fact3Length]; decide)
theorem fact3Join_189_201 : Memo.valid (kit.bits 3) 189 (win data3 189 12) = true :=
  splitFact (i:=189) (n:=6) (m:=6) fact3Join_189_195 fact3Join_195_201 (by rw [fact3Length]; decide)
theorem fact3Join_201_207 : Memo.valid (kit.bits 3) 201 (win data3 201 6) = true :=
  splitFact (i:=201) (n:=3) (m:=3) fact3_201_204 fact3_204_207 (by rw [fact3Length]; decide)
theorem fact3Join_207_215 : Memo.valid (kit.bits 3) 207 (win data3 207 8) = true :=
  splitFact (i:=207) (n:=4) (m:=4) fact3_207_211 fact3_211_215 (by rw [fact3Length]; decide)
theorem fact3Join_201_215 : Memo.valid (kit.bits 3) 201 (win data3 201 14) = true :=
  splitFact (i:=201) (n:=6) (m:=8) fact3Join_201_207 fact3Join_207_215 (by rw [fact3Length]; decide)
theorem fact3Join_189_215 : Memo.valid (kit.bits 3) 189 (win data3 189 26) = true :=
  splitFact (i:=189) (n:=12) (m:=14) fact3Join_189_201 fact3Join_201_215 (by rw [fact3Length]; decide)
theorem fact3Join_164_215 : Memo.valid (kit.bits 3) 164 (win data3 164 51) = true :=
  splitFact (i:=164) (n:=25) (m:=26) fact3Join_164_189 fact3Join_189_215 (by rw [fact3Length]; decide)
theorem fact3Join_108_215 : Memo.valid (kit.bits 3) 108 (win data3 108 107) = true :=
  splitFact (i:=108) (n:=56) (m:=51) fact3Join_108_164 fact3Join_164_215 (by rw [fact3Length]; decide)
theorem fact3Join_0_215 : Memo.valid (kit.bits 3) 0 (win data3 0 215) = true :=
  splitFact (i:=0) (n:=108) (m:=107) fact3Join_0_108 fact3Join_108_215 (by rw [fact3Length]; decide)
theorem fact3Join_215_221 : Memo.valid (kit.bits 3) 215 (win data3 215 6) = true :=
  splitFact (i:=215) (n:=3) (m:=3) fact3_215_218 fact3_218_221 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_221_227 : Memo.valid (kit.bits 3) 221 (win data3 221 6) = true :=
  splitFact (i:=221) (n:=3) (m:=3) fact3_221_224 fact3_224_227 (by rw [fact3Length]; decide)
theorem fact3Join_215_227 : Memo.valid (kit.bits 3) 215 (win data3 215 12) = true :=
  splitFact (i:=215) (n:=6) (m:=6) fact3Join_215_221 fact3Join_221_227 (by rw [fact3Length]; decide)
theorem fact3Join_227_233 : Memo.valid (kit.bits 3) 227 (win data3 227 6) = true :=
  splitFact (i:=227) (n:=3) (m:=3) fact3_227_230 fact3_230_233 (by rw [fact3Length]; decide)
theorem fact3Join_233_240 : Memo.valid (kit.bits 3) 233 (win data3 233 7) = true :=
  splitFact (i:=233) (n:=3) (m:=4) fact3_233_236 fact3_236_240 (by rw [fact3Length]; decide)
theorem fact3Join_227_240 : Memo.valid (kit.bits 3) 227 (win data3 227 13) = true :=
  splitFact (i:=227) (n:=6) (m:=7) fact3Join_227_233 fact3Join_233_240 (by rw [fact3Length]; decide)
theorem fact3Join_215_240 : Memo.valid (kit.bits 3) 215 (win data3 215 25) = true :=
  splitFact (i:=215) (n:=12) (m:=13) fact3Join_215_227 fact3Join_227_240 (by rw [fact3Length]; decide)
theorem fact3Join_240_248 : Memo.valid (kit.bits 3) 240 (win data3 240 8) = true :=
  splitFact (i:=240) (n:=5) (m:=3) fact3_240_245 fact3_245_248 (by rw [fact3Length]; decide)
theorem fact3Join_248_254 : Memo.valid (kit.bits 3) 248 (win data3 248 6) = true :=
  splitFact (i:=248) (n:=3) (m:=3) fact3_248_251 fact3_251_254 (by rw [fact3Length]; decide)
theorem fact3Join_240_254 : Memo.valid (kit.bits 3) 240 (win data3 240 14) = true :=
  splitFact (i:=240) (n:=8) (m:=6) fact3Join_240_248 fact3Join_248_254 (by rw [fact3Length]; decide)
theorem fact3Join_254_261 : Memo.valid (kit.bits 3) 254 (win data3 254 7) = true :=
  splitFact (i:=254) (n:=3) (m:=4) fact3_254_257 fact3_257_261 (by rw [fact3Length]; decide)
theorem fact3Join_261_293 : Memo.valid (kit.bits 3) 261 (win data3 261 32) = true :=
  splitFact (i:=261) (n:=24) (m:=8) fact3_261_285 fact3_285_293 (by rw [fact3Length]; decide)
theorem fact3Join_254_293 : Memo.valid (kit.bits 3) 254 (win data3 254 39) = true :=
  splitFact (i:=254) (n:=7) (m:=32) fact3Join_254_261 fact3Join_261_293 (by rw [fact3Length]; decide)
theorem fact3Join_240_293 : Memo.valid (kit.bits 3) 240 (win data3 240 53) = true :=
  splitFact (i:=240) (n:=14) (m:=39) fact3Join_240_254 fact3Join_254_293 (by rw [fact3Length]; decide)
theorem fact3Join_215_293 : Memo.valid (kit.bits 3) 215 (win data3 215 78) = true :=
  splitFact (i:=215) (n:=25) (m:=53) fact3Join_215_240 fact3Join_240_293 (by rw [fact3Length]; decide)
theorem fact3Join_293_300 : Memo.valid (kit.bits 3) 293 (win data3 293 7) = true :=
  splitFact (i:=293) (n:=4) (m:=3) fact3_293_297 fact3_297_300 (by rw [fact3Length]; decide)
theorem fact3Join_300_311 : Memo.valid (kit.bits 3) 300 (win data3 300 11) = true :=
  splitFact (i:=300) (n:=3) (m:=8) fact3_300_303 fact3_303_311 (by rw [fact3Length]; decide)
theorem fact3Join_293_311 : Memo.valid (kit.bits 3) 293 (win data3 293 18) = true :=
  splitFact (i:=293) (n:=7) (m:=11) fact3Join_293_300 fact3Join_300_311 (by rw [fact3Length]; decide)
theorem fact3Join_311_323 : Memo.valid (kit.bits 3) 311 (win data3 311 12) = true :=
  splitFact (i:=311) (n:=8) (m:=4) fact3_311_319 fact3_319_323 (by rw [fact3Length]; decide)
theorem fact3Join_323_330 : Memo.valid (kit.bits 3) 323 (win data3 323 7) = true :=
  splitFact (i:=323) (n:=4) (m:=3) fact3_323_327 fact3_327_330 (by rw [fact3Length]; decide)
theorem fact3Join_311_330 : Memo.valid (kit.bits 3) 311 (win data3 311 19) = true :=
  splitFact (i:=311) (n:=12) (m:=7) fact3Join_311_323 fact3Join_323_330 (by rw [fact3Length]; decide)
theorem fact3Join_293_330 : Memo.valid (kit.bits 3) 293 (win data3 293 37) = true :=
  splitFact (i:=293) (n:=18) (m:=19) fact3Join_293_311 fact3Join_311_330 (by rw [fact3Length]; decide)
theorem fact3Join_330_336 : Memo.valid (kit.bits 3) 330 (win data3 330 6) = true :=
  splitFact (i:=330) (n:=3) (m:=3) fact3_330_333 fact3_333_336 (by rw [fact3Length]; decide)
theorem fact3Join_336_363 : Memo.valid (kit.bits 3) 336 (win data3 336 27) = true :=
  splitFact (i:=336) (n:=4) (m:=23) fact3_336_340 fact3_340_363 (by rw [fact3Length]; decide)
theorem fact3Join_330_363 : Memo.valid (kit.bits 3) 330 (win data3 330 33) = true :=
  splitFact (i:=330) (n:=6) (m:=27) fact3Join_330_336 fact3Join_336_363 (by rw [fact3Length]; decide)
theorem fact3Join_363_375 : Memo.valid (kit.bits 3) 363 (win data3 363 12) = true :=
  splitFact (i:=363) (n:=6) (m:=6) fact3_363_369 fact3_369_375 (by rw [fact3Length]; decide)
theorem fact3Join_375_392 : Memo.valid (kit.bits 3) 375 (win data3 375 17) = true :=
  splitFact (i:=375) (n:=13) (m:=4) fact3_375_388 fact3_388_392 (by rw [fact3Length]; decide)
theorem fact3Join_363_392 : Memo.valid (kit.bits 3) 363 (win data3 363 29) = true :=
  splitFact (i:=363) (n:=12) (m:=17) fact3Join_363_375 fact3Join_375_392 (by rw [fact3Length]; decide)
theorem fact3Join_330_392 : Memo.valid (kit.bits 3) 330 (win data3 330 62) = true :=
  splitFact (i:=330) (n:=33) (m:=29) fact3Join_330_363 fact3Join_363_392 (by rw [fact3Length]; decide)
theorem fact3Join_293_392 : Memo.valid (kit.bits 3) 293 (win data3 293 99) = true :=
  splitFact (i:=293) (n:=37) (m:=62) fact3Join_293_330 fact3Join_330_392 (by rw [fact3Length]; decide)
theorem fact3Join_215_392 : Memo.valid (kit.bits 3) 215 (win data3 215 177) = true :=
  splitFact (i:=215) (n:=78) (m:=99) fact3Join_215_293 fact3Join_293_392 (by rw [fact3Length]; decide)
theorem fact3Join_392_398 : Memo.valid (kit.bits 3) 392 (win data3 392 6) = true :=
  splitFact (i:=392) (n:=3) (m:=3) fact3_392_395 fact3_395_398 (by rw [fact3Length]; decide)
theorem fact3Join_398_421 : Memo.valid (kit.bits 3) 398 (win data3 398 23) = true :=
  splitFact (i:=398) (n:=13) (m:=10) fact3_398_411 fact3_411_421 (by rw [fact3Length]; decide)

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Join_392_421 : Memo.valid (kit.bits 3) 392 (win data3 392 29) = true :=
  splitFact (i:=392) (n:=6) (m:=23) fact3Join_392_398 fact3Join_398_421 (by rw [fact3Length]; decide)
theorem fact3Join_421_454 : Memo.valid (kit.bits 3) 421 (win data3 421 33) = true :=
  splitFact (i:=421) (n:=10) (m:=23) fact3_421_431 fact3_431_454 (by rw [fact3Length]; decide)
theorem fact3Join_454_466 : Memo.valid (kit.bits 3) 454 (win data3 454 12) = true :=
  splitFact (i:=454) (n:=6) (m:=6) fact3_454_460 fact3_460_466 (by rw [fact3Length]; decide)
theorem fact3Join_421_466 : Memo.valid (kit.bits 3) 421 (win data3 421 45) = true :=
  splitFact (i:=421) (n:=33) (m:=12) fact3Join_421_454 fact3Join_454_466 (by rw [fact3Length]; decide)
theorem fact3Join_392_466 : Memo.valid (kit.bits 3) 392 (win data3 392 74) = true :=
  splitFact (i:=392) (n:=29) (m:=45) fact3Join_392_421 fact3Join_421_466 (by rw [fact3Length]; decide)
theorem fact3Join_466_488 : Memo.valid (kit.bits 3) 466 (win data3 466 22) = true :=
  splitFact (i:=466) (n:=8) (m:=14) fact3_466_474 fact3_474_488 (by rw [fact3Length]; decide)
theorem fact3Join_488_521 : Memo.valid (kit.bits 3) 488 (win data3 488 33) = true :=
  splitFact (i:=488) (n:=3) (m:=30) fact3_488_491 fact3_491_521 (by rw [fact3Length]; decide)
theorem fact3Join_466_521 : Memo.valid (kit.bits 3) 466 (win data3 466 55) = true :=
  splitFact (i:=466) (n:=22) (m:=33) fact3Join_466_488 fact3Join_488_521 (by rw [fact3Length]; decide)
theorem fact3Join_521_554 : Memo.valid (kit.bits 3) 521 (win data3 521 33) = true :=
  splitFact (i:=521) (n:=30) (m:=3) fact3_521_551 fact3_551_554 (by rw [fact3Length]; decide)
theorem fact3Join_554_561 : Memo.valid (kit.bits 3) 554 (win data3 554 7) = true :=
  splitFact (i:=554) (n:=3) (m:=4) fact3_554_557 fact3_557_561 (by rw [fact3Length]; decide)
theorem fact3Join_521_561 : Memo.valid (kit.bits 3) 521 (win data3 521 40) = true :=
  splitFact (i:=521) (n:=33) (m:=7) fact3Join_521_554 fact3Join_554_561 (by rw [fact3Length]; decide)
theorem fact3Join_466_561 : Memo.valid (kit.bits 3) 466 (win data3 466 95) = true :=
  splitFact (i:=466) (n:=55) (m:=40) fact3Join_466_521 fact3Join_521_561 (by rw [fact3Length]; decide)
theorem fact3Join_392_561 : Memo.valid (kit.bits 3) 392 (win data3 392 169) = true :=
  splitFact (i:=392) (n:=74) (m:=95) fact3Join_392_466 fact3Join_466_561 (by rw [fact3Length]; decide)
theorem fact3Join_561_573 : Memo.valid (kit.bits 3) 561 (win data3 561 12) = true :=
  splitFact (i:=561) (n:=7) (m:=5) fact3_561_568 fact3_568_573 (by rw [fact3Length]; decide)
theorem fact3Join_573_580 : Memo.valid (kit.bits 3) 573 (win data3 573 7) = true :=
  splitFact (i:=573) (n:=4) (m:=3) fact3_573_577 fact3_577_580 (by rw [fact3Length]; decide)
theorem fact3Join_561_580 : Memo.valid (kit.bits 3) 561 (win data3 561 19) = true :=
  splitFact (i:=561) (n:=12) (m:=7) fact3Join_561_573 fact3Join_573_580 (by rw [fact3Length]; decide)
theorem fact3Join_580_599 : Memo.valid (kit.bits 3) 580 (win data3 580 19) = true :=
  splitFact (i:=580) (n:=3) (m:=16) fact3_580_583 fact3_583_599 (by rw [fact3Length]; decide)
theorem fact3Join_599_613 : Memo.valid (kit.bits 3) 599 (win data3 599 14) = true :=
  splitFact (i:=599) (n:=10) (m:=4) fact3_599_609 fact3_609_613 (by rw [fact3Length]; decide)
theorem fact3Join_580_613 : Memo.valid (kit.bits 3) 580 (win data3 580 33) = true :=
  splitFact (i:=580) (n:=19) (m:=14) fact3Join_580_599 fact3Join_599_613 (by rw [fact3Length]; decide)
theorem fact3Join_561_613 : Memo.valid (kit.bits 3) 561 (win data3 561 52) = true :=
  splitFact (i:=561) (n:=19) (m:=33) fact3Join_561_580 fact3Join_580_613 (by rw [fact3Length]; decide)
theorem fact3Join_613_624 : Memo.valid (kit.bits 3) 613 (win data3 613 11) = true :=
  splitFact (i:=613) (n:=4) (m:=7) fact3_613_617 fact3_617_624 (by rw [fact3Length]; decide)
theorem fact3Join_624_632 : Memo.valid (kit.bits 3) 624 (win data3 624 8) = true :=
  splitFact (i:=624) (n:=4) (m:=4) fact3_624_628 fact3_628_632 (by rw [fact3Length]; decide)
theorem fact3Join_613_632 : Memo.valid (kit.bits 3) 613 (win data3 613 19) = true :=
  splitFact (i:=613) (n:=11) (m:=8) fact3Join_613_624 fact3Join_624_632 (by rw [fact3Length]; decide)
theorem fact3Join_632_639 : Memo.valid (kit.bits 3) 632 (win data3 632 7) = true :=
  splitFact (i:=632) (n:=4) (m:=3) fact3_632_636 fact3_636_639 (by rw [fact3Length]; decide)
theorem fact3Join_639_648 : Memo.valid (kit.bits 3) 639 (win data3 639 9) = true :=
  splitFact (i:=639) (n:=6) (m:=3) fact3_639_645 fact3_645_648 (by rw [fact3Length]; decide)
theorem fact3Join_632_648 : Memo.valid (kit.bits 3) 632 (win data3 632 16) = true :=
  splitFact (i:=632) (n:=7) (m:=9) fact3Join_632_639 fact3Join_639_648 (by rw [fact3Length]; decide)
theorem fact3Join_613_648 : Memo.valid (kit.bits 3) 613 (win data3 613 35) = true :=
  splitFact (i:=613) (n:=19) (m:=16) fact3Join_613_632 fact3Join_632_648 (by rw [fact3Length]; decide)
theorem fact3Join_561_648 : Memo.valid (kit.bits 3) 561 (win data3 561 87) = true :=
  splitFact (i:=561) (n:=52) (m:=35) fact3Join_561_613 fact3Join_613_648 (by rw [fact3Length]; decide)
theorem fact3Join_392_648 : Memo.valid (kit.bits 3) 392 (win data3 392 256) = true :=
  splitFact (i:=392) (n:=169) (m:=87) fact3Join_392_561 fact3Join_561_648 (by rw [fact3Length]; decide)
theorem fact3Join_215_648 : Memo.valid (kit.bits 3) 215 (win data3 215 433) = true :=
  splitFact (i:=215) (n:=177) (m:=256) fact3Join_215_392 fact3Join_392_648 (by rw [fact3Length]; decide)
theorem fact3Join_0_648 : Memo.valid (kit.bits 3) 0 (win data3 0 648) = true :=
  splitFact (i:=0) (n:=215) (m:=433) fact3Join_0_215 fact3Join_215_648 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_648

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

namespace EflAux0297
def unroll10 : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, z => (z % 65536) :: unroll10 n (z >>> 16)

def unbox10 : Nat → Nat → List (List Nat)
  | 0, _ => []
  | n+1, z =>
    let h := z % 65536
    unroll10 h (z >>> 16) :: unbox10 n (z >>> (16 * (h+1)))

end EflAux0297
open EflAux0297 (unroll10 unbox10)
def p43_0 : List (List ℕ) := unbox10 8 0x14e0001014b0001022b000100e9000102700001018f000100c9000100cd0001
def p43_1 : List (List ℕ) := unbox10 8 0x19f000102660001026500010025000101480001018b000100c9000100cd0001
def p43_2 : List (List ℕ) := unbox10 9 0x1290001004b000101890001025c000100cc00010050000100c9000100c80001004f0001
def p43_3 : List (List ℕ) := unbox10 9 0x12000102650001024000010014000100de000101890001018f0001008f000101280001
def p43_4 : List (List ℕ) := unbox10 10 0x27a0001019c000100a30001006c00010055000101280001012900010050000100c0000100460001
def p43_5 : List (List ℕ) := unbox10 8 0x244000100f800010086000101ec0001020d0001027000010025000100ca0001
def p43_6 : List (List ℕ) := unbox10 9 0x282000102830001012b0001027000010128000101290001026100010262000101480001
def p43_7 : List (List ℕ) := unbox10 9 0x1d0001026d000100f9000100be000100a0000100a1000100b3000100520001018a0001
def p43_8 : List (List ℕ) := unbox10 10 0x4d00010010000100cf000100be0001028200010270000100a3000100140001025c000101710001
def p43_9 : List (List ℕ) := unbox10 9 0x27a0001014a000100cf000100a0000100a100010282000102830001012a0001018f0001
def p43_10 : List (List ℕ) := unbox10 8 0x143000102420001028500010263000102830001027000010148000100cd0001
def p43_11 : List (List ℕ) := unbox10 10 0x6c000100c6000100820001012300010243000100cb00010053000100c8000100ad000100490001
def p43_12 : List (List ℕ) := unbox10 8 0x188000102730001018b0001018a000100ca000100cb000100c9000100c00001
def p43_13 : List (List ℕ) := unbox10 9 0x14e000101e800010273000100cf00010282000100860001026200010148000100c90001
def p43_14 : List (List ℕ) := unbox10 10 0x82000101af000101480001027900010054000100df0001018a00010023000100cd000100810001
def p43_15 : List (List ℕ) := unbox10 10 0x22f000101340001028300010082000101d1000101e9000100a2000100c100010084000101280001
def p43_16 : List (List ℕ) := unbox10 10 0x13d0001001100010000000101d10001014a00010244000100ca000100de00010129000101480001
def p43_17 : List (List ℕ) := unbox10 10 0x1280001024200010269000100840001023a00010285000101df000102830001027a000102400001
def p43_18 : List (List ℕ) := unbox10 11 0x7e00010181000100330001005e00010023000101740001022b000100a400010051000101280001018b0001
def p43_19 : List (List ℕ) := unbox10 10 0x1430001022d000100b100010007000101a5000100160001014e000100b300010148000100cf0001
def p43_20 : List (List ℕ) := unbox10 10 0x28000100fb0001004c000101290001018f00010032000100b0000100cf00010086000100c90001
def p43_21 : List (List ℕ) := unbox10 10 0x2660001002e0001016b0001027a000101e800010123000100ce000100a100010086000101290001
def p43_22 : List (List ℕ) := unbox10 9 0x282000100250001019f0001014300010016000102660001018b000100b8000100c90001
def p43_23 : List (List ℕ) := unbox10 9 0x14e00010285000101df0001022f000102790001022b0001018a000102830001012b0001
def p43_24 : List (List ℕ) := unbox10 10 0x28700010013000100330001024200010082000100ce000100b30001001400010050000100c90001
def pack43 : List (List (List ℕ)) := [p43_0, p43_1, p43_2, p43_3, p43_4, p43_5, p43_6, p43_7, p43_8, p43_9, p43_10, p43_11, p43_12, p43_13, p43_14, p43_15, p43_16, p43_17, p43_18, p43_19, p43_20, p43_21, p43_22, p43_23, p43_24]
theorem length43 : pack43.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open EflAux0297 (unbox10)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p42_0 : List (List ℕ) := unbox10 8 0x9c014d0002009d000d0002018b014c00020248014a0002000b000e0002024a0270000200c800cd000200c9009c0002
def p42_1 : List (List ℕ) := unbox10 9 0x25014c0002012c00c90002018b014c000202410148000200c900210002025b018b0002003a018b00020182011800100003005000c90002
def p42_2 : List (List ℕ) := unbox10 10 0x5100090002017600c9000200c800cd000200cd0051000200c90050000200cc005100020050004a00020209014d000200c800550002014800cc0002
def p42_3 : List (List ℕ) := unbox10 11 0x24000da0002012e001200020242018d00020241018d0002012800de0002022e012e00020243022e0002013f018f00020228018b0002017500da000200dc018900140003
def p42_4 : List (List ℕ) := unbox10 12 0x5700500002024b00560002005600400002006d020c00520003019a00a50002012f00a5000200550056000200410050000200530051000200c600a40051000300c100c70002004000460002
def p42_5 : List (List ℕ) := unbox10 10 0x2300149000200f800ca000200cd00ca0002008000b0000200e0013f000201ec0025000201d5019c0025000300c50149000200cd0098000200ca00860002
def p42_6 : List (List ℕ) := unbox10 10 0x24b0056000200e802620002024a02700002012b02610002014a0148000200e702490002014900a50002019d02630002014b00a4000200e7005700a50003
def p42_7 : List (List ℕ) := unbox10 9 0x148004a0002014a00b30002028302420002018a009b00020027004300020027000f0002006900730002009e00af00780003005d00530002
def p42_8 : List (List ℕ) := unbox10 13 0x14a00b30002009e00ce0002022b012b0002007a00cf000200ce00690002009a00cf000200b7007a0002001000b60016000300cf0014000200ab009e000f00030171009a00020010005d000a0003004a000f0002
def p42_9 : List (List ℕ) := unbox10 10 0xb00cf0002018e000e00020248014a000200e400ce0002018f00e10002020e014a0002006900cf0002005300cf000200ce00690002014b00a40002
def p42_10 : List (List ℕ) := unbox10 8 0x28302420002005300030002012c00b40002004300250002012c00b800590003002700e0000200250270000200cd00ca0002
def p42_11 : List (List ℕ) := unbox10 9 0x82004b000200670049000200c80084000200c800a2000200fc0009000200f400cb0002008400a20002018e005300020243022e0002
def p42_12 : List (List ℕ) := unbox10 8 0xc3018a00020228014e000200ec00c9000200c800c20002018b014c0002018800c1000200cb00c0000200ca00c90002
def p42_13 : List (List ℕ) := unbox10 10 0xc900860002014e000e0002000b00cf0002014800f00002014e012b00c9000300a2009b006e000301e800800002006800070002009b001b0002017600c90002
def p42_14 : List (List ℕ) := unbox10 12 0x1af00d40002002001480002019c008b0023000300ab0020000200a80023000200c600df000200c60020000200840054000200cd00370002018a009b000200cd007a000200cd00980002
def p42_15 : List (List ℕ) := unbox10 11 0x17300d80002028300840002018a014d0002015a01b500b40003013400c60002012c008b000200c100030002018e013d000200c100e30002018e00530002007a00530002
def p42_16 : List (List ℕ) := unbox10 10 0x1af00d400020224016c0002007e01720002014a00c20002000000ca0002014800b9000200ca0032000200800011000200f200ac000200ca00de0002
def p42_17 : List (List ℕ) := unbox10 9 0x17300d80002028102400002026b0245000202810086000202780173000202830084000202400247000200da02690002024200d80002
def p42_18 : List (List ℕ) := unbox10 11 0xac0078000200330046000201a900cf0002000900ac000200420033000200cf007e0002004b0074005c0003007800620002000900070002005100090002003a018b0002
def p42_19 : List (List ℕ) := unbox10 10 0xa20025000200cf00d000020148004a0002014a007c0002014a00b30002014e000e0002007100cf0002004b00750002017000cf0002003a018b0002
def p42_20 : List (List ℕ) := unbox10 11 0x1440012000200d5009d000200ce00d2000200c90086000200c9008c000200ce008600020032004e000200cf00a1000e0003006300220002007100cf0002008600cf0002
def p42_21 : List (List ℕ) := unbox10 12 0x9d00020002007d01b200a10003016c0094007b000300ad00c7002e0003006f00ce005400030002002e0002006a007b0002007d003e00020144001200020047003f00020003003f00ce000200ce00860002
def p42_22 : List (List ℕ) := unbox10 11 0x26600c900020025014c000200b800c90002018b00b30002012700b300100003012c00c900020010000e0012000300b000250002005900c90002018b014c0002003a018b0002
def p42_23 : List (List ℕ) := unbox10 10 0x10100bc0002014800aa000200eb00be0078000300e7007e000200bc0013000200c000aa005a0003005c0025000200ac00780002000900ac0002022b012b0002
def p42_24 : List (List ℕ) := unbox10 11 0x198003a0002006d0013000200d200b40002019b008300060003003a003d000200c90084000200570050000200a80076006a0003003d00710002019f016a000200ce00d20002
def pack42 : List (List (List ℕ)) := [p42_0, p42_1, p42_2, p42_3, p42_4, p42_5, p42_6, p42_7, p42_8, p42_9, p42_10, p42_11, p42_12, p42_13, p42_14, p42_15, p42_16, p42_17, p42_18, p42_19, p42_20, p42_21, p42_22, p42_23, p42_24]
theorem length42 : pack42.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open EflAux0297 (unbox10)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p41_0 : List (List ℕ) := unbox10 3 0x248014b00ce0003014900cd00c8000300ca006f00680003
def p41_1 : List (List ℕ) := unbox10 4 0x12c014c00c90003018b0050002100030148002100c900030106018b00c900140004
def p41_2 : List (List ℕ) := unbox10 4 0x12c014c00c9000300cc00c9005400090004014900cd00c80003014c00cc00550003
def p41_3 : List (List ℕ) := unbox10 5 0x24000da018b0003012a0240018b00030240018900da0003018900d8012c00160004018b00da012e00100004
def p41_4 : List (List ℕ) := unbox10 7 0x24b00c6005600400004024d004100500003024c0051004000030053024a0041005200510005024c004000460003024a0041005100470004004700c00050005100460005
def p41_5 : List (List ℕ) := unbox10 4 0x14900980025000300c5014900ca0003014900cd0025000300cd00ca00250003
def p41_6 : List (List ℕ) := unbox10 4 0x24a024800a50003014800a4014b0003014a014900e9000300ea024a00eb00e600a40005
def p41_7 : List (List ℕ) := unbox10 5 0x1480052007300030148004a005200030014018f0043000f00040148005300270003009e00a00075005d00530005
def p41_8 : List (List ℕ) := unbox10 5 0x14a00cf00b3000300ce009a0073000f0004012500cf009a000300ce00ab001000690004000f009e007300690004
def p41_9 : List (List ℕ) := unbox10 4 0x248014b00ce0003018f014a00ce00030052014b00cf0003000b0249000e0003
def p41_10 : List (List ℕ) := unbox10 5 0x248009800030003012c00ca00c100030053019e014d0025000400e70098005300140038000500cd00ca00250003
def p41_11 : List (List ℕ) := unbox10 4 0x149008b00c8000300840189009c00030009006b00530003006700cb00090003
def p41_12 : List (List ℕ) := unbox10 4 0xec00ca00c9000300c800ec00c900c10004018800ca00cb00c2000400c800ee00ca0003
def p41_13 : List (List ℕ) := unbox10 4 0x6e006800c9009b000d0005009d001d000b0003006e008600a40007000b0005008000cf000e009b00750005
def p41_14 : List (List ℕ) := unbox10 4 0x1b5009b00840020000400ce00cd00820003015300ce008800820023000500cd005400810003
def p41_15 : List (List ℕ) := unbox10 6 0xc1014d0054000300c10021014d0003012c00b400210003009c014d0084000300b4005300c6003e00840005005400c100030003
def p41_16 : List (List ℕ) := unbox10 5 0x14a00de00b800ca0004014a00ae00ca0003014a00b800de00ac0000000500de003200ca00ae000400ca00b800000003
def p41_17 : List (List ℕ) := unbox10 5 0x281027800860003012a027801280003022502690128008600840005024001df017100d8000400da0242017101dd0004
def p41_18 : List (List ℕ) := unbox10 5 0xe70062005c003a00230005004600780062000700040009007800510003000900720046005100620005005c00290042002300070005
def p41_19 : List (List ℕ) := unbox10 6 0x14a00fb007500a200250005014a00cf00b30003014a00cf0025000300fb000e003a00250004004600f000a20003004b00c300d000070004
def p41_20 : List (List ℕ) := unbox10 6 0x59006a0022000300b3000c006a002200040059007100ce000c000400750022006a000300a1009d0032001200220005000e003f00940071007700280006
def p41_21 : List (List ℕ) := unbox10 5 0x6b003e004700120004003b018400ce0003005b0184007b00120004003e007b00ce000300470059003e003f00020005
def p41_22 : List (List ℕ) := unbox10 6 0x12c014c010600120004012c014c00c90003014c016a005900a1000e000500c9014c0025000300b300b00059012c00250005003a012800c900160004
def p41_23 : List (List ℕ) := unbox10 6 0xc600c000be007800090005000200ac00c600c0000400c0002300ac000300c600aa00230003004f005c00ba0078001c0005000f00b8005a00020004
def p41_24 : List (List ℕ) := unbox10 7 0xaf0057005000010004003d00130082008400500005005700ce00a80003003d00f800c9003a000400ce00130085001400040082006d00060003008300500006001400010005
def pack41 : List (List (List ℕ)) := [p41_0, p41_1, p41_2, p41_3, p41_4, p41_5, p41_6, p41_7, p41_8, p41_9, p41_10, p41_11, p41_12, p41_13, p41_14, p41_15, p41_16, p41_17, p41_18, p41_19, p41_20, p41_21, p41_22, p41_23, p41_24]
theorem length41 : pack41.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open EflAux0297 (unbox10)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p33_0 : List (List ℕ) := unbox10 17 0x18e018b0002018d0188000200ce00cb0002024602410002014b00f3000200c000c7000201d2018a0002000f000a0002012800cc00020189014e00020101000900020103000b000200c500ca000200cf00c800020002006d000200c900540002000d00080002
def p33_1 : List (List ℕ) := unbox10 20 0x27c00140002018e018b0002026202610002026600cd0002005b00cb0002003b00c9000200c900730002027a00cf0002007f00e6000200b40021000200a800ce00020282000a0002018a003b000200ca00790002007800510002018a00830002000600100002007c00550002006200a50002005500220002
def p33_2 : List (List ℕ) := unbox10 18 0x27a018d0002018d01880002018c000800020209006b0002026202410002014d00c90002014900cd000200a800ce000200a300ce00020149004b0002006a0024000200e200c8000200ca0011000200e600cc0002014c004e0002014b000b00020054007d0002007900500002
def p33_3 : List (List ℕ) := unbox10 22 0x27a018d00020267001000020283022a000200d0008300020057010500220003027600cf000202460241000201af01ac0002014f014d000200df00cb0002014900cd000200ec000100020282000a0002007a0053000200550024000200ad002400020057007e000200d300da00020087004c0002005f00260002007c00550002008500fa0002
def p33_4 : List (List ℕ) := unbox10 22 0x14d00c80002024501db0002012c007e0002014e00cb000202460241000202730270000201cb018c000200aa00cc00020025005a0002007f00cc0002007900820002014a005d0002007c00cf000200d5008600020026018b000200a300240002024101880002012b00dd000200240086000200510056000200d300da0002005a00550002
def p33_5 : List (List ℕ) := unbox10 19 0xbc027400020278022e0002024700d80002003a00cf0002018d01880002012c00c80002018802420002022800a0000202460241000202450228000202730270000200e500cf0002027f0156000200cf009a0002008201890002005600860002012a00cc00020023004c0002002700480002
def p33_6 : List (List ℕ) := unbox10 18 0x18e018b0002018d01880002004a00c80002026202610002027a00cf0002014c00c80002014f00cb0002005500cc000200e500cf0002014900cd000200e300c9000200e100cb000200c400ce0002012a018f0002012b0129000200ca00cc000200e700cd0002000c00090002
def p33_7 : List (List ℕ) := unbox10 22 0x27c023c000200f800ca000200b5014c000201880242000200020052000200a20015000200ec00a2000200b900a40002018e00c100020282000a000200a000170002005700500002000f000a0002009a00550002012800cc0002007f00560002012f002400020081005100020051005800020054007d00020079005000020052000c0002
def p33_8 : List (List ℕ) := unbox10 23 0x27c027000020263022800020278022e000202750186000201ee003a000200b000220002024602410002013f014b000200ab00870002022e00cd0002018900e3000200f80149000200ee00ca000200f500b00002007a00170002006a0080000200cd00160002022300220002009f00ca0002002400860002007c000e00020057007e0002005c00250002
def p33_9 : List (List ℕ) := unbox10 29 0x278022e000202620261000201440022000201510149000200aa00cc00020186014a00020148014a000200b101290002009e01470002023100b0000200e70004000201eb019c014b000300cb02290002002400a40002005600cb000201ea01ec000201e901cf0002005700870002011900530002009e00510002014900a60002019b0064000200e600a60002000e00560002012b00dd0002005100560002012f002400020022014b0002007d00530002
def p33_10 : List (List ℕ) := unbox10 23 0x27c001400020132022a0002018e018b0002023d0238000200b5014c00020007002600020007000200020148014a0002009e0025000200a30084000200b300110002012a00ce000200cf014a0002007a002f0002018a00e000020149004b0002018a01370002008100100002018b0023000200a000e0000200b300850002008a01480002014b000b0002
def p33_11 : List (List ℕ) := unbox10 24 0x27c02700002027e00800002014000160002002500a20002007d00ce000200e500cf0002027f01560002000700ea00020282000a000200cf014a000200b400150002007a002f0002017401d4000200ce008b000200b3007d000200a3014c0002018a01370002002400140002004300040002004300520002009a001000020014004c0012000300850041000200d300da0002
def p33_12 : List (List ℕ) := unbox10 26 0x283022a0002007b005200020242022a0002018e018b0002023d0238000200e500cf0002014b00f3000200f80072000200a200bf00020149014400020282000a0002014b00ce0002009f0042000200e0018e0002000400ce000200eb014b0002018e00df000200b2012a0002009e0017000200ae00520011000300a00017000200e00079000200b3007d000200a000e0000200a1009e0002000f000a0002
def p33_13 : List (List ℕ) := unbox10 24 0x12a022e0002018e018b00020129003b00170003022e01430002014702350002002500a2000202460241000200ba00b9000200b40021000201ec0038000200b400790002005f0081000201ec0148000200600021000200ac002500020008003c0002018a00e00002008701480002007a0017000200ca00530002009f00ca000200870003000200e700cd0002006200a50002
def p33_14 : List (List ℕ) := unbox10 25 0x283022a0002014a007700020078018f000200a000ca0002003200560002005900200002006300a4000200a00061000200b900a40002010100ca0002014d007a000200ca008600020084005400020056003c0012000300060041000200d500860002018b014c0002018a0137000201e901cf000200ca00cc0002012800cc00020074003800020087007e0002007900500002000400540002
def p33_15 : List (List ℕ) := unbox10 27 0x283022a0002018900840002023d0238000201440012000202730270000201c8018f000201ec003800020148014a0002014d007a000201c30027000202420170000200b10129000200cd007e0002012800da0002000d0065000200430078000200a500b500020149004b000200f80025000200a1009e000201ea01ec000200c100e3000200ca0053000200ab004e000200e700cd0002006f00430002002700480002
def p33_16 : List (List ℕ) := unbox10 24 0xce008d0002018800e200020141007e0002024602410002027302700002005000800002014a005d0002010100ca000200800015000200c30065000200040012000200a300500002008800770002003d00b5000200d7005d000200db00b60002019b0064000200dd00af00020072006b0002012b00ca0002012b00dd00020128002500020074003800020054007d0002
def p33_17 : List (List ℕ) := unbox10 21 0x27e008000020283022a0002014000160002007a000d000200ee000300020209006b000200b20140000200b2003a000202450228000202730270000200b500fc00020282000a00020245012f0002022700da000200cf009a0002006300440002014b00ce000200da00ce0002012b00ca0002002701890002009e00140002
def p33_18 : List (List ℕ) := unbox10 27 0x27e00800002019a0065000200f800ca000202570023000200ee00030002026202610002018e00860002014900cd00020244018a000201490144000200e30023000200da01ec0002008001490002014d007a0002018900e3000201ec0148000201e901e801480003000700ea00020282000a0002022f019a000200a10007000200030053000200430027000200cd00160002005700500002012c0027000200e700cd0002
def p33_19 : List (List ℕ) := unbox10 27 0x27c023c000200ce005700020054004a000200e000ca0002014b0049000200ca00c00002018f0148000200e100cb0002006b00ce0002005600c60002018e00c100020040006c00020282000a000201290046000200410050000200cf014a000200ea00cf00020149004b0002012a00cb0002009e0051000200a200460002012b01290002005100400002009a0055000200ce00460002005300540002006b006c0002
def p33_20 : List (List ℕ) := unbox10 23 0x18e018b0002022e01430002023100b70002012c00c80002027302700002014b00f30002000200520002008000cd000200c8008d0002004000350002005a0053000200840054000201280084000200a20063000200da00ce00020149004b000202410188000200c400cb00020189014e0002006b006c000200d800c1000200ad00cb0002000a003e0002
def p33_21 : List (List ℕ) := unbox10 20 0x18d01880002000000c2000200cb018a000202460241000201d2018a000200e300c9000200e100cb000200c10083000200cf014a0002018b014c00020040008a000200e800cd0002009d00c800020188014f00020189014e000200850041000200a3018d0002006f0043000200c500ca000200cf00c80002
def p33_22 : List (List ℕ) := unbox10 23 0x283022a0002014000160002018a00c9000200c90016000200320056000200fb00f6000200a200bf0002004c00ba000200760070004f000300a600610002005f003d0002003100a4000200b900a40002022700da0002003d00b50002006e00560002018a003b00020008003c0002012b00ca0002004900570002012b00dd0002000600cc000200e600cc0002
def p33_23 : List (List ℕ) := unbox10 24 0x26700100002018d0188000200b2003a0002014400120002001700cc000201af01ac0002014f01050002018a01880002018f0148000200e000030002005f0051000200720077000200b3012b000200b400af0002003d00b50002006f000f000200a500b50002018a00e0000200e70004000200a600810002005700500002008600cb0002007700680002000600100002
def p33_24 : List (List ℕ) := unbox10 24 0x84005a000201d4022f000200b100ba000200ca00ac0002023100b70002014400120002014f014d0002014f0105000200d900c0000200dc00f80002012500490002005f008100020061002b000200b900a400020058005f00020148014a000200e300c9000200ba012c000200a4008400020076003a000200cf014a000200e600cc0002006f00430002000b000e0002
def p33_25 : List (List ℕ) := unbox10 26 0x132022a0002027501860002018d01880002014a018d00020129022900020086018a0002007500cf000200cc00070002012d00c90002022d01ea000200cc00800002014d00c90002022d00c200020057000d0002018f0148000200af00a6000200e000030002012d00cc0002014a005d000200f000fd00020057000700020046006a0002006e00420002009800570002000b000e0002000d00080002
def p33_26 : List (List ℕ) := unbox10 23 0x18e018b0002018d01880002018c00080002018b014b0002027302700002014f014d0002018a01880002018b0189000200c2014e000200c100c6000200cb004f00020148014a0002000f000a0002014c00cc0002009d00c80002009800cd00020188014f0002006b006c0002014c004e00020098004a0002000c0009000200ce00c9000200ca00c10002
def p33_27 : List (List ℕ) := unbox10 25 0x283022a000201d4022f0002026702340002026100bc0002026b00d8000201af01ac000200e400120002018e0086000200a200cb0002018f01480002008f006e000200a800ce000201280084000200600021000200130053000200ce00ab0002000a00310002006900030002012a00cb0002003900cb000201e901cf0002006b00200002007a0081000200e700cd00020098004a0002
def p33_28 : List (List ℕ) := unbox10 22 0x18e018b0002018800e200020012014a000200cc00800002014e00e3000202430086000200f5000b000200ab00e8000200b80000000201ec00380002001100350012000300f7004b0002007f00cc0002000b006f0002018f0148000200f0018f00020148014a0002002000ab000200d50086000201290011000200ca00110002007900500002
def p33_29 : List (List ℕ) := unbox10 26 0xca00ac0002026100bc000201060148000202460241000200f800000002007e000900020152014a0002009b0011000200de00b900020002005200020025005a000200cd0009000200ea00b9000200c800980002014b0049000200a800ce0002018a00e0000200ce00ab0002018a0137000200020023000200430027000200820189000200610020000201290011000200ca0011000200e700cd0002
def p33_30 : List (List ℕ) := unbox10 21 0x18e018b0002008900430002022e0143000200cb018a0002012c00c800020246024100020273027000020009019c000200ec00c80002014e00ca000200e00003000200cc00010002008400540002005200250002007a00530002008201890002012800cc00020189014e0002005200cb000200ad00cb000200ca00c10002
def p33_31 : List (List ℕ) := unbox10 30 0x27f01560002014d00240002018f012a000201af018d0002024201da000200b800bb0002009300c1000201710084000200c900030002001000810002012800c9000200260154000200b80149000200ba00b90002014f014d0002014f0105000200af00f300930003007f00e60002001000e6000200e400120002014b00f300020242013f000200fe007d000200c100cb00020053007a000200df00cb000200c3007a000200d700c90002000100510002008300fc0002
def p33_32 : List (List ℕ) := unbox10 26 0x27e008000020056018b000200120083000201880242000202460241000202730270000201af01ac0002012001020002024500110002014a0083000201510149000200860149000200c70022000201c8018f000200f400d5000200aa00cc0002018c007b00020152014a000200de00110002007f00cc0002012300c40002007c00cf000200cf014a000200cf008a000200e600cc0002007c00550002
def p33_33 : List (List ℕ) := unbox10 25 0x278022e0002018b01d30002024900860002022800a00002023801880002022d00230001000302460241000200c4018b0002022d01ea0002018b014b0002024502280002018c01710002027302700002027f015600020242013f000200cb00780002018c00840002014b0023000200cc000100020188014f0002012800cc0002012a00cc000200510056000201280023000200ad00cb0002
def p33_34 : List (List ℕ) := unbox10 26 0x27e02650002027c02700002026302280002014e014c0002018800e20002027500c9000202620261000200ed00cb0002024e02710002012d00c9000200cb012e000200c200c80002027302700002014f014d000200ec00c80002018a0188000200e100cb0002018900e30002018a00e00002018b014c000200c100e3000200ca005300020053004200020189014e000200c800510002012c00ca0002
def p33_35 : List (List ℕ) := unbox10 26 0x22c00120002018e018b0002000200160002011d00cf000200cc00a600020186003a00020009002200020170013a000200740072004d000300cc00070002014a00880002000100040002013f00b5000200b10024000200400024000201830051000200b801490002018e008600020186014a00020148014a0002007c00cf0002002300130002012800cc0002007800510002005c00250002000b000e0002
def p33_36 : List (List ℕ) := unbox10 27 0x18e018b000201c6007b0002027600cf00020209006b00020106014c000201440012000200d1014300020090004c0002027a00cf00020265013f0002014400220002003e00fa0012000300f0018f000200a800100002008600c90002006600a10002007c00cf0002003b00770002018a003b000200b3007d0002018b014c0002018400250002007b001000020083005d0002018a0083000200230054000200ce00c90002
def p33_37 : List (List ℕ) := unbox10 23 0x267001000020059003f0002007100cb000201290229000200cf00910002015c013a000200b200130002001700cc0002027a00cf000200b000250002004c014e000202730270000201cb018c0002008600c9000201d2018a000200a2003f000201490144000200d500860002007b0010000200510001000200cc00510002000c0009000200ce00c90002
def p33_38 : List (List ℕ) := unbox10 24 0x278022e0002018e018b000202670234000200bd0007000200b2003a0002018500cf0002007e001500020149006a0002027a00cf000200740072004d0003012c00c80002022d00c2000201d2018a000200a800ce0002007e00e70002007c00cf000200a400ce000200b50078000200cb0229000200c80078000200780051000200ce001500020054007d000200cf00c80002
def p33_39 : List (List ℕ) := unbox10 26 0x22c0086000201c6007b0002005402670002012902290002012001440002000000c2000200c900730002006f012000020144001200020186003a0002000200cc0002027302700002007d0012000200cc00cb0002007e002b0002008600c9000200a800ce000200a10007000200a400ce00020076003a0002005100170002004700420002008600cb0002007800510002003e005e00020054007d0002
def p33_40 : List (List ℕ) := unbox10 26 0x278022e0002014000160002014e014c0002026702340002012902290002022900a600020177007e000200a201a50002014a00e7000200b20140000200c800100002014400120002018500cf0002002500a2000200b3007e0002012c00c80002001200cc000200f0018f000200fb00c9000200e300c90002007e00e7000200cf014a0002018b014c0002012800cc000201280010000200cf00c80002
def p33_41 : List (List ℕ) := unbox10 26 0xce00820002023d02380002026202610002005c0074004b0003017200870002023e0082000201cc00150002003200480002009d00200002007100cb0002000200cc0002000700020002014f00cb0002005500cc000200c90003000200590020000200450010000200e300c90002009d0005000200250041000200a70023000200e600cc00020050005e000200ce0015000200440020000200ce00c90002
def p33_42 : List (List ℕ) := unbox10 25 0x18f00bc000200d000830002002700a00002014d00c800020023005a00020098000700020026004d000200bd00070002005500cc0002002700cb000200cc00cb000200c8008d000200a800ce0002014d007a0002022f019a000200d7005d000200a400ce00020049005e00170003004b00070002018a0137000200ca00cc000200c800780002005a0055000201700083000200ca00870002
def p33_43 : List (List ℕ) := unbox10 27 0x278022e000202400189000200d00009000200a600210002018d01880002014e014c00020147023500020098007c00020227004f000200d400fe00020147002800070003018500e60002003e00a50002007100cb0002022900a6000201440012000200cc002800020241027600020078018f0002007e0009000200f0018f00020282000a00020241018800020189014e000200e600cc0002014c004e0002007c00550002
def p33_44 : List (List ℕ) := unbox10 29 0x278022e00020235014c0002026202410002012c005d00b80003022a00a50002001202610002026702340002027500c90002024501db0002026202610002001002780002010600cd0002019f00c90002012700cd0002026100bc00020150005d012800030021012c0002026600cd0002018b01d3000201440012000201060148000201c8018f0002005400cd00020148002100020282000a0002001200a50002018b014c0002023100b00002005000c90002
def p33_45 : List (List ℕ) := unbox10 26 0x27c023c0002018d01880002012901880002025a006a00020209018c0002018c00080002020d006f0002023d02380002014d000d0002012d01880002014c00c80002005400cd000200cd00090002014d00c90002014900cd000200e300c900020148004a00020149004b0002014900a6000200e200c8000200a3018d000200e700cd000200e600cc0002014c004e00020098004a000200fa00c80002
def p33_46 : List (List ℕ) := unbox10 24 0x27e00800002018e018b0002003c005c0002012b00130002000400c60002001500030002000900510002024e0271000200b8014900020100014e0002014e00ca0002006800f000020148014a000200040012000200a40013000200cf003d000200b50078000201280025000200780051000200770068000200a4006500020025004500020128002300020050005e0002
def p33_47 : List (List ℕ) := unbox10 23 0x283022a0002018e018b000200c500070002003a00cf0002018e0145000b0003018d0188000200ee00030002023100b7000200b5014c000200c900730002027f01560002005000800002018d0050000200b3012b00020148014a0002012b018e000200ab00c500100003004b00070002018b014c00020040003c0002005600860002000b000e0002000d00080002
def p33_48 : List (List ℕ) := unbox10 25 0x242018b0002027d019a000200b300af0002027600cf0002018b013d0002004e0058000200c90073000200010076000201440022000200cf0014000202490086000200cf0083000200820013000200f0018f000201490144000200f801490002007c00cf0002018a00e0000200b7003400020084000c0002019b0064000200ab004e0002018a00830002005000c9000200ce00c90002
def p33_49 : List (List ℕ) := unbox10 28 0x1700a1009f0003004700cf000201d4022f0002003d009200380003007d0001000201c6007b00020209006b0002023100b70002008900ca0002000100760002014400120002007500cf000201440022000200070002000200c700220002027f0156000200c5003f000200a800ce000200ba012c0002022f019a000200ca00af0002006e0073000200170021000200cf003d0002012e00cf0002003e012e0002006f0043000200ca007b0002
def p33_50 : List (List ℕ) := unbox10 29 0xa6002100020084009f0071000300720005000201ee003a000200d500b0000200f800ca0002014c007b00020106014c0002016d00b00002012d00c90002008300800002027f01560002024201da000202430086000200c600c5000200a800ce0002007e00e70002005000d00002018a003b0002009f005c00020040003c0002019b0064000200f700140002005700500002006200230002007b0010000200c20027000200060010000200ce00c90002
def p33_51 : List (List ℕ) := unbox10 29 0x243018a0002027d019a00020140001600020235014c000200ab004a0002027501860002019a00650002018e018b000200b7003c000200ce00570002025700230002024501db0002023100b70002014702350002018f01320002002101e8000200c600c5000200a60061000200e300c9000200ba000e000200ba012c000200f801490002005000d00002007e0050000200da00ce0002018b014c00020057007e000201280010000200ce00c90002
def p33_52 : List (List ℕ) := unbox10 29 0xc80013000201a80085000200ff00c8000200d0008300020080007b0002014e014c0002000400c6000200ca00ac00020027000f0002010601480002018c007b00020242013f0002000200520002018c008400020100014e000200b800000002014e00ca000200a800540013000300a800ce0002012b018e0002007e00e7000200e700040002012b00ca000200c80078000200c000ac000202400081000200ce0015000200ca007b0002010100090002
def p33_53 : List (List ℕ) := unbox10 24 0x27e02650002027c0270000200bc02740002022c00120002027e00800002026302280002027a018d00020278022e0002024200d800020283022a0002027c023c0002012e01b500be0003024001890002018900840002012c00800002026100bc0002018f01320002024102760002024602410002024502280002018b00de00120003018b01890002008201890002012800de0002
def pack33 : List (List (List ℕ)) := [p33_0, p33_1, p33_2, p33_3, p33_4, p33_5, p33_6, p33_7, p33_8, p33_9, p33_10, p33_11, p33_12, p33_13, p33_14, p33_15, p33_16, p33_17, p33_18, p33_19, p33_20, p33_21, p33_22, p33_23, p33_24, p33_25, p33_26, p33_27, p33_28, p33_29, p33_30, p33_31, p33_32, p33_33, p33_34, p33_35, p33_36, p33_37, p33_38, p33_39, p33_40, p33_41, p33_42, p33_43, p33_44, p33_45, p33_46, p33_47, p33_48, p33_49, p33_50, p33_51, p33_52, p33_53]
theorem length33 : pack33.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open EflAux0297 (unbox10)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p32_0 : List (List ℕ) := unbox10 19 0x18b0184018e00e700c900050068005000cf006e0046000500ce006600c9000c004e000500c800e3018a00cb0004018100cb018800c90004014f022a00c800ca00040249018c018f00cf0004014b0248018a009b00cd0005014b00c80098004000470005024a00cf00c9000a000400c00081000f0050005e0005004000ca008100c80004014a008500c9008300810005006400c100c80000000a000500cb009a0049000e0047000500ce00cf0072004b005c0004000600cd024800cb0008000400cc005e00430083000400ca00810045005c000900000006
def p32_1 : List (List ℕ) := unbox10 24 0x12d00b3002500c900040286018b005400b400b001280006027800cd000e0231000402820271018200b7018f00050250015400b00025003a00cd0006018f01060271005400210005014c00590186002100b00005022a010600cd00c900590005006f00660078005800590005002500ac00cb00cf0004014800cb002200cf000400cf0083007c003b0025000500cf00c90054004e00040228002300e600cb003e0005027a00b900ce007900540005024a00cf00c9000a0004000800ce009900270004002600100043002700140006000600c900cf00230014000400500083000c005800040058000e0050001b003b000500c9012d00ca00230027005000060090007f005c007c00ca00580006004e00580087005400080005
def p32_2 : List (List ℕ) := unbox10 25 0x2700223023c024001890005026000ce000200d10009000500cd00c8014d018801490005027d018800cc017300c80005006e0189020d00cc00c9000500c80149020d023a014c0005014800e600cd01490004014c004f014d00c900a7004e0006024a014d00e200c9000400fa00c9006a005c003f0005027a00b900ce007900540005009900bd00cd00d3000c000500ca0072001500440008000500ce006b007f00510024000500a8014b007b01490055000500c80050004900200011000500cc014d00a30099003f000500c90148004900a3000c000500c9000b0008009d005000050015020800ca00090020000500110175014800400043007b000600ca00c8007f000b0004014b009c007b007600240044000600cd006f00cc000f0004005c00fa000f00cc00540005
def p32_3 : List (List ℕ) := unbox10 25 0x228027a024502470004022a010600cd00c9005900050189007e00cb000a000401280083007e007d00070005012a001200c90024007d000501aa001200cb00c90004014f001200dc00c300010005014d00de008100d700120005024a00cf00c9000a0004000100cb010f0081005100050248014b00cb00cf005300050246007a004e00570004024000c700cf007b008100050081007f008f00c100100078000602480079010000d8007e00810006008100510106007d007800830006007900cf00d8007c001200050081000c00c900cf000400050103008d00160085000a0006009100f800240078005b0005007900cd000c005100c9000500cd00df0010008b007c00850006008100cb007e007800510003000600ab002000c9007a0053000500060022009300ec007a00550005
def p32_4 : List (List ℕ) := unbox10 27 0x59018800c7007c009d0005016900d000b2009200cb0005018800e10240018b00cb0005007b01a00280027d018800050249018c018f00cf000400220086010400cc0004024100550078007c00cf000502700078014a00cf009a000500fa00dd00a90149007c00cf00060240007f016f00dd00cb0005000000d400990021003a000500e2002200af00f5007d0005003d012800450056000400050240012f00240188003b00000006006c012c0024005a000400210242018b024100030005006800220021003e003b000500940068006000240025003800060021007d006c00390056002600040007007d003a006300230052002700060081005e0067003e0056003c003a0007006c00070074006700390000000600380090008d00640055003f003900070022007a0041003a00550005024800a8003a00270022003900060026005e0038004100030005007000070023004500220005
def p32_5 : List (List ℕ) := unbox10 23 0x242018d0086012e00100005027e00bc022e00820004022c027a022e001600040242022c0082012a00b800050228027a02450247000400560078012e014b0004012a012e014b00eb00cc00cb00060001022d008d014b00040249018c018f00cf0004024100550078007c00cf000502700078014a00cf009a000500d8014a0038004100c7012c00120007014e000800cf003c001000050188018b02490052000402200038001b00a400c700270006014a0005008200480055000c00060228001600cf00230004012a00bc014a00c400cc0005024002430189002500100005012c01890173000c005100c800060242001000a0006100cb00050241017300010027003e0005022d0260014e02420241014a0006
def p32_6 : List (List ℕ) := unbox10 22 0x248018c00ce00ca0004000d00fb0099004a00cd00080006014800e600cd01490004024a014d00e200c90004006a000b00cb00c90009000500cf00c90054004e000400c800e3018a00cb0004012d00e1005100e200c8018b0006012a012e014b00eb00cc00cb000600ca00c80149006f000400ce00c000cd000900690005024a00cf00c9000a00040129014d00cf00cc0004018e0052009b0041000a0005024f00c00043005400c60005005200c600cf006a00450005018a01890248005300040188018b02490052000400c90148009e004d000400ca0057009b004f0045000500c800ca00530009000400cd024800cb00080004
def p32_7 : List (List ℕ) := unbox10 33 0x1e800a0008700cc0002000500a400cc007d003b00540005004c004a006b007b006a0022003b000700a000ca0140005200530005019c00e40013007900540005014a00c10122006400020005027a0129006d0057005000050052005100ca00c6006800490006000f0022004c00040041000a000600e600cc00ea00a600040147012400cc007f008700050243019a00ea00b0005000050053012e00220017005000050056005000430041000a00460006009a0055004a005100240004000600cc000c006e005000460005014c007f00240052000f0005004c00e400180015005500050052006a003d0022001300500006006c00cc007f0081002400530006003b0057004c0056000c0005014a0051012e00410056000c000600c7006c006d00110068000a00060047000c006a0040003b001300060055009c001300220018000f0006000c000a007f00400054001700060002005700150058005600090006007f0072006d00110041000a0006003d01280045005600040005009a00530050003b0017000500560079001100490050001e0006000a005300570079000c005100060002004600530045000c0005
def p32_8 : List (List ℕ) := unbox10 32 0x1db0223023c02400189000500b0003d0033006300500005000e012900b800a6009800250006024a007b007c00dd01020080000600380087005300b0004400050246019b0223003d005c0005002400e600f7002500160005006d0033001f002200dd008600af00070246007a004e00570004007a001600240044003d00050020000e007a0038001600050044007a006100ae00160005001f007c00220050002400170006014900e60098007b000e00170006000500e600b800ab005700980006014900870189003d00040149005300ca007a003a00050024008f00b800ab0057009800060149011100800005004e00530006001700c500610005001f000500ca00330087000500160005009800bb00160053001400050189009f00240050000400e30017007c008700250086000600980061007600200017001f001600070149007e009f0014001600050032007c008b009f007b003d0006014b007a00350022000400200086002c0024000e00050149012e0053002200a600ae0006018900e30149006a004e00050079006300500022005c00140006
def p32_9 : List (List ℕ) := unbox10 36 0x870222014500cc00cb00050087012800cc0045007d00a4000600cb00570051008700bb000e0006008700a4003d0069000e0005001e01280105005700dd000e000600a50112007d00e10039007f0053000700cb014a00b100b0009b0005000e007d00560039007f005300060081014a00b100b0009b0005003b00cb01ec00cc001e00040006001e014900b100cc007d00cb0006014a004500b00051007d000500e600cc00ea00a600040022011000a6008700e6000e0006005101860169013a014901050057000701480099007f00e80087000501d800e100e70057002200050128005600cb014b009e00050004014b00a600e70022000500a40053007d00990022003b00060147012400cc007f0087000500a60053009900a4001e000500e7000e00a40056005700050148007d011000c4007f003900060057008100510099007f001e0006000e0045001c007f00530039001e000700cc00a60064001c007f0056000601ec019c0148000e0004000e00040128009e0087000500b000a4009e008100870005014800a400e10024000400050056014a00ea00e8009b006b000600dd014800e7011200cc00050024012a01ed00e700570005007d00a4005600a60057000500a500e60222014500cc00cb0006
def p32_10 : List (List ℕ) := unbox10 31 0x14d0025006900030053000500250023004300810011000500ce014b009e00a20052000500cf00ce00430003001d0005004a00b5007a0046000d000500270078000d008a00110002000b0007000b0014000f002600110005014a00a100ea0013005300040006002500310052005c0006000d0006000700530010000400110005000200a4004000520027002e004200070148002500a2007a004a00070006007400b5000d014d001300a40058000700b300970002004a0023000500ce008100cf0004000c000500c1014c007c005d0027005c0006008500be001d00140026000c00060025000b0013005200850005004100ae00f800260002000500ce001400430011000400130040002600070097000c0006014a0023000c001400520005014800cf00520026001100050026007c003400110042001000060078003c0053002600580013000601490013002800310041000b00060052000400d10065007a00050027005300060004000d0005008400cf003c000d000700050046004a001d0003004100140004000700ce0010000c005c000300020006
def p32_11 : List (List ℕ) := unbox10 36 0xe0014c001600ce0004004c0024002500cf001600140006007d005900520041003d0005000f0022004c00040041000a0006014a00ce007d003d000d00050043007b0052004b0006001c00130007014a00a300cf0025001000050003009e001600850074000700060010009e008500740007000500d500ce0043001600100005012500c0006500ce0007000500060080000d00150024004d0006014c0014007a00d3005d00070006001300e500d40025004b000500b7004300bf00c000220085000600120069007b00340085007a0080000700140065003d0034004300590006022a003d0072003400430059000600740030009a00100025003d0006004d00030015002200100005007b0065003d0034004300590006009e0022001d00150014000500b5001500ce0013007d000d000600ce0052003100300046000d0006001400b70052006900590005003d00b700800059004c001600060022000f00140043001200100006008b003100240013000a00120006004a00b5007a0046000d000500140069007b00340085007a00800007001200b6002500060004000f000600240052000f005d00160005004b00b701c5008b00250005014c00df002200cf000600050022007a004a001d000a0012001000070069014c00c0000d000a0005
def p32_12 : List (List ℕ) := unbox10 35 0x2820271018200b7018f0005024c01cf00110101014a0005018e0052009b0041000a0005007d00ce0015007200b6000b000600c000b70026003d002900690006014b019c00eb00a000cf00520006003d0011019c00eb00a000cf00520007009f016900d7004c00040041000a0007000a014500170026005200050052004b000b007b00ce00040006020d018f014a00b30042000a0006005c00a0007900b3004b000500e0018e014700b200ce00050017012a00ce009f007900b30006018e020e014b00db003d00790006014900c00052002600150005012a00ae004b0058001c001100170007005c009b00cf009e0004000e0006018f009a004b0058000400170006003d00a2014500a00004000e000600cf000f009e000e009b0068004c0007024200b7014500530052004c00060068001300b300aa004c009b000e0007014b0013004c00040041000a000600e100b700220079009f000500cf000f007900a500410005007900a2014500a00004000e0006007900e100530046004c0005024800580052007b00cf003d00060149012a00aa009b007d002600060011009e00530046003d000e0006009a020e014b00db0079000500ce014b009e00a200520005018f018b00d100ce007d00050053000a00bf007900cf0005
def p32_13 : List (List ℕ) := unbox10 32 0xe900ba001300b800810005014d0025006900030053000501480080009b007a00430005018b002100380050000400cd008c00530086008000050242019c00a200cd00ca0005027e012a00b0026200530005003c0023019e0242000300050048007800c700cd00140005018b012900bb0087000200050081004800b40098003b00050060012a008c0062009c004e000600c7019c0078012c005f00050148001d005900b000230008000600170050002700530014000500ae0081007800210099007700060036005300600035001f0020003b00070023024100bb018a0002000500080034009b003c00140002001300070003004800cd001300170005006f0017000800580043003b0006003b00320053003c004e002c00060073008c0033006f001300250006004300320021002000170005001d00210013001a00530005004e001700350076002000270006009800590058001f0003002000170007009900030036005c001a0027000600ca00c70021006a002700380006012a008000200081005f00050028003b00210048003a0005014d00c200990053004300080006
def p32_14 : List (List ℕ) := unbox10 31 0x8100ce00ca007a00ba00050148024a00cc0009006a0005018b0021003800500004014800dd00b9006e00560006000600ce0041008d0063000b0005014a00ce0081005000040005005900dd00b8005000790076000600c3007900780059001f00200081000700bb00a000780023001f0056000600ca00b10038014a00590005002000b10038014a005900050041007a00dd006a00790017000601490148007e0054003a00050148004f005600870017000500cc00c6009e002000040005001f008100350059000b0005014a00f700ae0050007900870006004100590076004f006000180006009c00590009008d0042003c000600a400990054002000090017000600790018009e0032003a005e0006007700860041002000040005009e00ce004100c3006a0005007800730060005400170005018b0049001200560038000501490042009e007900040005003800dd0050006a007600170006001b00790078005400580005002000ce00540023003a0005018b014a00a00023001f005600060038002b00030041000400060006
def p32_15 : List (List ℕ) := unbox10 31 0xe0018e00b80025000400af00c7009b0014008400080006000f014800a000ca00270012000600b400b8018f0012000400c1014d00dc00b80084000500a3007a009b002500380005014d00250069000300530005014800cd00ca00a300080005014d0223014400ca00cd00050027000300ca006501490005006a000f0046000d000300250006004600c1007a0008001f00190006002500f900ca00b3005300050027014900a1005f005d004e00430007002700b10059006a0049004200060189014d00b0006a00a3004b0006014a009900cd00c600a5009b000600c70025009f00cd00070005014a00a300c700780025000500ca007700cd00a0005f00120006005f009b009f00ab000f00490006014a0129009f00c1000d0005009b005d0053000d001f004600140007000f004600ca009e0053000d000600420099007e005300120005002800e3004b0025006f00120006009f009900750052005d00050084000f005400520025000500c7004b018e0052000f0005018900e30149006a004e0005018a0189024800530004
def p32_16 : List (List ℕ) := unbox10 34 0x3a00640084002b000b0005014a00ce0022005000040005018b014a00a3009e003a001200060042003b00630015001200030006000b006c00ca007e00120005002b0084003d005200250005003d000b0015002500120005005901450022000600540005007d00ce0015007200b6000b0006008d0036005d006b00540022003b0007006c01450022000600540005016b008400380052007e0016000600ca008700800032002500380006006400ca00c300a3005200050065007e0036006e003b007d00540007003b0050006e00160059000f000600ce0041008d0063000b00050003002900250022001c000f000600030080001f003b006c001c000600250012000b002200040005006e0050002500420003001200060006009c00c400740041007d006c0007008400160050001c000401490052009900220015000500ce0037005d00650006003d000600e2002200af00f5007d00050072006e003b002d008700540052000f0008008700a30052009e00120005004100030025000f000400060006018b00380003005000040084000f00540052002500050038002b00030041000400060006001200b6002500060004000f000600ce00e2006c009c0052000b0006
def p32_17 : List (List ℕ) := unbox10 34 0x244018900da017500160005014a00b200d00003000a00100006014b01c70041006b000f000500ca009d00730063009900160006000800af00cf008000c500050006012b006b0007009a002500050005022a00de00a2006b0005008000050046000a0016000d0003000700cf000f00fc00a1009a000a0006014b000d0043009d00b20005009d00ce007c0073004d0005002700fd00af00440007000500c5018e00ce007a002700050065022a00de00a2006b00050117012f00cf0099006b00690006006300ce0048000f004b00410006009e00ea000f006300050014000600be01ef003a00a3006900050006006b00a7000d0016000b004a0010000700e60050006d000300100005006900d0004b00500027003a000600b300cf00e500a700990005000f005000280080000e000500c500cf007a004a00280005002500c50065004d0005000b00060099014a00160065000f000500eb00ce007a00ca00270005009d00cf00a2006d0050000500c5019900b4014a00ca0005004600ce007a000b005000270006019b012b00cf0099000b000500ce0041008d0063000b00050027000f00460043000d00030006012500c0006500ce00070005
def p32_18 : List (List ℕ) := unbox10 28 0x14900cd00570053007a003c0006024400380180012a00230005014d005300b7008600160005027e012a00b0026200530005014800c1003c0007000e001400060279002700f8003c00cd0005014d0223014400ca00cd0005019a00500086004e0025000e000601840148007e00a5008600050003014900af00cd0019008000570007024200d400ed00270086000501e900b700da006300430057000600b4014d007a00e9001600c20003000700e3014d0025019a001600860006019a00cd012e00270004014900dc00a100cd001600140006012e014d00ca00a500980005003c0023019e02420003000501e900b400ba00c5007a00050016003800ca014900590005022b00140038001d007a005300060149012a00b0024200b70005018a014700030025000a00070006003801e800e900b0005300050027000300ca006501490005022b0267014d019b0244000501ec019c0148000e0004018a0189024800530004
def p32_19 : List (List ℕ) := unbox10 34 0x9b014800cb004a00530005028200f900e700e1000400ca014b024b00c101290005026100c100c700cb005600550006024f020c009b006800480005027a0129006d00570050000500ce00c1009b009e004b00410006026100cb020c00c0006d009b0006024b0098004b00a500480005024b00ca00a1005100480005014b01c70041006b000f0005024b00cb0208005000490005024a00ca00a1005100480005014a000e000b0047004a00510006024b005600e1020d00ce0005014b005700cb00e50004006c00ce006a005500460005024f00c00043005400c60005014b004600a5004a005500540006006d00a10048004b004700510006026000e8019e004300e70005004600e400ce009a00500005024b00c7012f00cb00560042000600ca005100990069000e00050052005100ca00c60068004900060248014b00cb00cf00530005024a00a1004b00470051000e000600cb009a0049000e00470005019e00a5005700e9018e0005019b012b00cf0099000b0005014b019c00eb00a000cf0052000600ce014b009e00a20052000500e7000e00a4005600570005014b0054006b000b004a00400006
def p32_20 : List (List ℕ) := unbox10 29 0xce00cb006a00370059000500c800ad006c008200530005014900d800be00bc0053000500ce008b0002005a00090005000b00ff014900c40004009f00cb0060000a000000020006014900cb00c80039000400ce00b5005200380048000500cd00ce0035004b00380005003e009c005400cb004b002a000600cd00880028001f00490003000600cd008c005300860080000501490088006e0030005400380006014a0138009b005400000005014900cd008600ab00540005003e0088002800350009000000060035003f006e001f004900030006003500a0003e006b005a0005014a001b0063004b000a0003000601490040001b0086002a00420009000700b600cd00ac001e005a00090006008200520031003700c8003f000600350080001e009900cb00530006001f000200600038000a0005003800c8005300180000000a0006000b008400ce009f00400028000600ce008c00410063004b000a0003000700ce00c6013800a800c4005400060188018b024900520004
def p32_21 : List (List ℕ) := unbox10 27 0x18902450247012c00040189014c014e00c7000400c8014e006f00cf0098000500ed00ee00c000c80040000500ca00ec012c00c900a10005014f022a00c800ca000400fa018b0101014a00cf0005008300ca0000008100c80052000600c8014d00cb00c30087008100060098012e00c900c100830081000600c90122008a00a300680005004000ca008100c80004014800cd00ca00a300080005006a008300cf0050006d0005014a008500c900830081000500ca004300cb0000006600420006004300980000008500660052000600c300680050004000420005006600ca008100c800520005009f00cb0060000a000000020006014a00c10122006400020005009800c00068008e00ae00cd00600007006400c100c80000000a0005022b0267014d019b02440005006400ca00c300a30052000500a300e300cd00410008000500cd024800cb00080004
def p32_22 : List (List ℕ) := unbox10 33 0x5000b5012d00fd00cf0068009d000700cf003a001b0015000400c901060037001300100005003300a400a2002b000b000e0006004c00cc008600000004003a008800610035004300000006012d006100a2009b0001000500c90001004f0080000b00050148005600bf000b001500050148006700a20057000e00050080009b000e0051003c00010006001b007500b1004900010068000e00070044003c0035002b003d0010000600a4003c00310007003b00000006000b0006003100000007001600060008000d0051003a001b002e000600c900150013004f00080005004f008600570067003c0005006e00cc00440068000e000500b7009d000600370010000500070049005900670037006e00420007005000bf005e00750056003c0006001a00670008003d0004006700ba007000350051003b0006014e005700500015009b000000060042002d003a0006003b001b00160007009b000b004a003c000700100006014e000800cf003c001000050008005800160043001a004400010007014800dd00b9006e00560006000600500033003d0061000e000500ca0057009b004f0045000500da005f0059000e0057005100080007
def p32_23 : List (List ℕ) := unbox10 34 0x600590057005800080001000600cc00c7005000590012000500c00081000f0050005e0005014800cb003d001500040051007000350033000f005000060066001500030068003d00100006000f005f00570043001200100006001d00cc0058003d0017000500f800cb00640004005e00080006005100b00050005900100005018a0004001500cb0056000500a500dd008e005100060005014f003a00cc00b50004000100cb010f008100510005003400a700b0002e00a1005900100007001200a600a800a2000f005e00060056000300100050005100080006014f004400810050000400050003002e00dd00a50017001a0006005600a80006005f00500005000600ac005e00a2000f00080006006f006800510050005e00170006001d00a500890068000f0005006100700033000f00560050000600af0061000f004400010008000600a200330066006100580001000600e700c7006800a1005700500006000f003500860081000800100006000600030068003d00120010000600cb006300320051005e00150006003a00eb00a0005700510008000601e900b700da006300430057000600dd014800e7011200cc00050057001700b0008600500005
def p32_24 : List (List ℕ) := unbox10 30 0x1400148004c0075005d0012000600ca00ec012c00c900a10005014800c9005d0063000e00050129014d00cf00cc000400a5000b0081000e004c0005014f008400a400cf000400cc004f0061004900430001000600a500b100f800cf00a1000b00060012008100b20061004c005f0006008100bc00ca001a005f0005004f00ba00bf008400b90005003f002e0084004c005f00050061007300b9008c006f005800120007001200e300ba00bf008400b9000600cf000100b900b800810005008100a900a10064003f000500cc00b9000e003f00040005001700c90029005a0046004c0004000700290001003a0043001a00040006001700a00084002c0029000400060001008100ba00b7000b002b0017000700a0008400c0006f005a003f0006000e00980037000100170005007500a500a7006a0012006f000b0007003a00640084002b000b0005006a002c0017001f00610064005800070076003a00db0037005d000e0006009d00c900a4004900430005005a014a00b900ca00a100050081001f006f00580012003a0006
def p32_25 : List (List ℕ) := unbox10 39 0x6e00630042005d000d0005004d0129009f009800e000630006000d0098004f0046002e00010006014a0057012b004d012900c90006006f000b000e00e40045004d0006009d000800800059005700010006009b00cc006800730007000500c9008000cf005d00010005006800750080004f00a60001000600cf00fd0057009b004f004c00060001009b00f600af00e000cc00750007000b012d00c90008006f006a0006014800c9005d0063000e000500c200f600af00e000cc0075000600f000fd00f600e900cc0086000600cc00a400c900e9000e000500c90080012900e000630005014e006f0080001d00460005014a012900e000630057000501480121000300a200c5000500c7018800cf00cc0086008000060129001d008f000e00590028000600c7004f001d004d00010005008000cf006e0007004d0005004500a2004d00630001000b00060068012d000800a2006a000500f000c900cf0075001f00010006014a00860042012700080001000600980007001f009b005d0046000d0007012d006100a2009b00010005006e017000420003006100050098009b004f004c004600050061009d00a20063000e00860006000b00f600a4009f000e005d00060045009b00f600e000cc00750006006100a2012900f0009800e00006009f00cc006f006300420003000600c90001004f0080000b00050129014d00cf00cc0004
def p32_26 : List (List ℕ) := unbox10 25 0x248018c00ce00ca000400ca00c9006d0249006a00050148024a00cc0009006a000500ca00ef018900c900c00005014f022a00c800ca00040249018c018f00cf0004024c014900cb00c90004018a00cc00cb00c8000400cc0099009a009f000e0005018a014b014900c90098000500c60171014d00c9000a009800060069009c000c004b0045004300090007014a00cd0046009f0099000c0006014b00c8009800400047000500680042014c0040004d000c000600ca00ec009a00980068000b0006024a00cf00c9000a0004006e00cc00440068000e0005014b01c70041006b000f000500cb009a0049000e00470005009e00ce004100c3006a000500cd0099000d004600430041000600c8024900c600c00009000500c90148009e004d000400cd024800cb00080004
def p32_27 : List (List ℕ) := unbox10 29 0xb400b8018f0012000400b800cb006b00130004012800d7007f00cb00010005014d00de008100d700120005027a00b900ce00790054000500c30013018a00b900810005008700540021005800010005004a00820054002100580005019800fe008b00cb00210082000600ce001200210039007900050039007a001d004a00120005007a00ab0081007200ce00010006009900cd0054000a001200050023005800870059000a000500690036007f0081002100530006004a001e003700690060003c0006006e00cb006000870081005400060148009b0086001b004a00010006019c00e40013007900540005014d00370087007a00820005017100d5006b009800200039000600200082006b001d00670069000600130099001200790082000500f800d500ce00cb009b000500210060000a00200013000500e40148003e008b00210084000600ce00c300820084002100540006008100c300cd007900870005009b014800cb004a00530005
def p32_28 : List (List ℕ) := unbox10 28 0x27c019b022e014800040149012000f7005600c4007f00110007009000c4004b0038002000050079014a00bb00ca0050000500ae0087001200590050000500d8014a0038004100c7012c001200070059007f00900080004b0020000600cc00c70050005900120005014e00b9008600ae00040188007e0030007f0080000500ab009800bb00ae0027003f0006009900d5008600ab00200087000600c700bb0012007f0080000500ca00c40030007300870005000b00ff014900c40004014800c4008600de005000050021000b0020001a00410013000600cc00ca001a0020005800130006014a008600c2003f000000130006000000d400990021003a00050012009800ae00270020000500610148007f0098006a0050000600ca00380056000b0012000500be00c700c200350058001200060011014800f700be00ae00580006005000cc008000210056000500ca00c70021006a00270038000601480099007f00e800870005
def p32_29 : List (List ℕ) := unbox10 34 0xe0018e00b800250004014a00020020005000040027009b003f0054001d000501480080009b007a0043000500e0008800230009000200000006005400020087005200c80081000600c800a800300050001d003a0006007e00cd00340018005a00800006014800b7002300cd001d00ca000600ce0038008100000009000500cd00c800b8007e002500540006003a003f00c8003700230011000600b700d6006600270054001e0082000200080054003700230009000200000006005200b900a8007a00840005014b00b900a8014800cd00540006009b00b900a80081007a0084000600c80080006a00c6009b0009000600b90063005a00340052003a0006018c018e012900110081000500ce008b0002005a00090005003a00880061003500430000000600880037004900110027003a00060009009b00820052005400050000007a0082006a0020000501ea00f7008800b700c200200006011e0066007e00de0037005200200007008100ca0084007e00230054000600e000ef0098001e002b00110006014b00270084003a0052000500250023004300810011000500e00080007e00b900810005009b0090007e008100200038000600e00009009b00ca00c800520006
def p32_30 : List (List ℕ) := unbox10 24 0x38006b001b00ca0042000500cc00a2008f009e00540053003e0007014e0053019900ca000900050121014900c3012300540001000600c800ad006c008200530005018c008200fe00610052003e000600ca00a0014900c8000400b400ad00cb00820004014900e3006900cb009b0005014e00bc00fe00cb0025000500cc00c200ca002500820005002100cc00690084007a00530006014900d800be00bc0053000500a0001b009b00ca00040069014900b400c8000900050009008200b5009900210005000300cb0027004300ca0001000600a3007a009b002500380005006e0025007a00090042000300060025012f007a003800430005014d0053013600a00052000500a000ca0140005200530005018a00e4008400270021003e0006018a00cc00cb00c80004
def p32_31 : List (List ℕ) := unbox10 33 0x240005300b900df00c90005014b00e6007a000300c9000500c9014b00d700c300bb000500fe008600cb00c10084000500c1014d00dc00b80084000500c9003100f300dd00b80005012a001200c90024007d00050081014900cb00c90004012800d7007f00cb00010005002400c900de0053007a00c1000600df00dc007f00e4008100050010024c0084007d00bb007a00060083014900bb00780012000500830103014d00cb00c90005014b00ba0093008100100053000600af00bb009300c900ba0010000601aa001200cb00c9000400cb00af003100dd00840005002400dc00e400260081000500fe016f007f00e600dd00c90006002600fe00dc00fc0004014f001200dc00c3000100050083024c007d007a00ba0005018d00fe015400cb007800100006014f00bb00fc00e400cb000501d500e40128014d00dc00de00060053014900c3016f00dd00cb0006001000df012800d700c300b900bb0007014d00de008100d70012000500c10033007d00b9007a00b800060240007f016f00dd00cb000500ad00cb0093008d007d00830006024c014900cb00c90004
def p32_32 : List (List ℕ) := unbox10 35 0x80027d0036007b008300860006007c014900c7008300850005008300120149008000040099014a001100350080000500e600de00cc0083008a000500e500dd00a90149007c00cf000600cf0080018800cc0012000500d500800188005600cc00210012000700a901dc00550149007c00cf0006007b01a00280027d0188000500120083012000d6007800cc0006018c00f4012000c70012000500830280027d018800dd00050249018c018f00cf00040021018b018c014900e600cc0006024a007b007c00dd01020080000600fa018b0101014a00cf000500de01490101007f0012000500de012000fa0089009a0085008300070011012300cf00f400cc000500f7018f012000cf00cc000500220086010400cc00040083019e009a01230080000500cc0102007800a9007b00830006024100550078007c00cf000502420123009900d600c70012000600a9007c00f700fa00890085008300070149012000f7005600c4007f0011000700de007c008a005600c4007f00110007024c01cf00110101014a0005019e024600120102014900050078002200aa0099008600050080007f00de00cc008a0005018c018b00cf007f0011000502700078014a00cf009a0005
def p32_33 : List (List ℕ) := unbox10 33 0xad01ef0115009e00510080000601dd024701e800c400b60051000602410001012e00ad0084000500cb014b012e00860080000500230171019800e600cc0005018b01ef002300cc0080000500560078012e014b0004012a012e014b00eb00cc00cb0006024100b6019a014f00a000050228002300e600cb003e0005022d01dd0128015a003e00050246027e00da01d3012e01d90006018800e10240018b00cb000500d8019c00cb014b00840005014f0089005100da00cb00010006018c018000e10023008000050188027600e600b6012800cc0006005100cc012e0078014f003e00060001022d008d014b0004009e0240019800e600cc0005006701eb014b00cc008f0005027e0265014b024001eb0005018c01ca00a0019e00210005014f024701e800c400b60005017100cb01eb00da00010005012a012e00eb014f0021003e000601dd019c00b600c3008d00800006018b017101ea0158012a0023000600cb01ef002300cc0080000500d8024200eb00cc00210080000600cb00be012a0023014f0005014b00b600cc003e0004014b00eb018b00cc00cb0005
def p32_34 : List (List ℕ) := unbox10 30 0xca00ef018900c900c0000500ed00ee00c000c80040000500c000ca00ec00520042000500c000ee0053005000c200c90006024c018b012f004100c80005005100c1018800ef00c9000500ca00500188014e004200c3000600e0022b00c300e300cb000500ca00ec012c00c900a1000500c800e3018a00cb00040189022c024e018b00cb0005004200c800cb00a100530005018100cb018800c90004012e014e005200cb00c8000500c8019a014f0040012d0005004000500188004200c30005012d00e1005100e200c8018b0006018a0053019a014f00e300c90006024c00c1014f018a00ca00c9000600ed00ef00a300c90004018300ca00a300cb00c30052000600510053012c018100a200e300cb00070050012f018900a100e000ca0006014d00e10043024c00a1000501880228012f00ee005300cb0006024d014e00c2005000ed00c8000600e001800050014c012c00ca0006018b00ef00a300c90004014f022a00c800ca0004004100ca00430052005300400006
def p32_35 : List (List ℕ) := unbox10 32 0x100860078004000240013000600cc00140033000200400005003300a400a2002b000b000e0006014a0051001600cc00010005001400510045005e000000040006004c00cc0086000000040023000100740004004b001a0006012800b3014800140012000500cf0014002d002b0001000500b1018e00420022000b0005007e002400cc004d005f000500d30024002500cf0016001400060148004d0078000e0004002200c3007c0051004c00140006000200b8014e002500090005014800b5000200e700220000000600a2012100b500cc0025003a000600cf0093002b0016000b00040006002c0029003a0033002a00510009000700120005011200290033000200400007004a004d005100220002000000090007018c00b300240009001300050074001b005100220023003a00060040004c007e0051001b0001000600070045001a000b0022000200130007008800c300a400a2005c002d000000070000002300b30148001400120006010600cf007100a2010f0005014a00e700050051000e0016000600e700cc00cf00a60004002400f1007c00cc00860005000200cc004c000e004000420006
def p32_36 : List (List ℕ) := unbox10 37 0xa8002200cf003e001200050275016e00b8019f012c00590006027600fa00c3007c00b8000500c900cf0025002c0004026500d300b0003b00ce0083000600c3018a016900830004003f007c001b004c0014000500660090015f00540047001400100007000c00b3006e003300020005005b00b000ce00220004014c000e004700c9005900160006003f007c0140003a004a001400060025005400e800cf006f00470006011e003a014c00ce00e900c90054000700c300a1007b0002001a006a003f0007001b008300540028007d0093000600fa00c9006a005c003f000500b30088003a004a0012000500ce003f000200360059001b0006003f00b3006e0033001400020006003b0086002e000e005b00590006002500c300a1004e00140005004700fb0022005900100005009d00ce005b0059004e00470006013001360059016d007d004e0014000700bd009000ce0054007c0005007b00ce0032002300540005004c004a006b007b006a0022003b000700cf00a10025004e001400280006002300ad00b3001a003b00470006000e007d0063003b0025000500d30143007d00b000cf000500cf00c90054004e0004008d0036005d006b00540022003b0007018f018b00d100ce007d0005007c00c9005c00140002000500c900cf002300140004
def p32_37 : List (List ℕ) := unbox10 29 0x7500f000cb00b30028000500ce00cb004b0074002f00170006004e005100c9009d00090013000600860148006300c900a1000e0006001500cf00370009000e0005014e011e00cf00cc005100050013008600cf000c0004014e013a00ce00a5005e0005014800cc00d2001700250005001000ce002200090004014800cb002200cf0004005100ce000100a200c9008600060010013a00cf007b00cb0005002500b000c900170004003f0022010600c900280051000600ce00c9000c000b0059000e00100007007100cf0028002d002f00010006006a000b00cb00c900090005002200a500170076000b0010000600c901060037001300100005002500a100cf0075004e0010000600ce00cb006a00370059000500e6006a00590022001a0013000600040141004c002500120010000600cc005f00a2002500090005001a00a50051000c004c0022003f0007002500ce00b200cc00cf000500cc00b9000e003f0004000500cb006300320051005e00150006
def p32_38 : List (List ℕ) := unbox10 30 0x3a022b0149019f01e8022e00060229003a00c7007e006f00070006022900b800a400cb003e0005027a005e004d001700830009000600c600b20083001300740005007c005e003e0083004d00050023004d0083004b001e005e000600130024007e00c8007800050023004d00090024005e00130006016900d000b2009200cb00050023001a0054004d002400150006005400cf00cb00240083000501280083007e007d00070005004d006b00c80063000700050072005d006a003e004600150006007e0036005e005100070005018e00cb00cf0078004d0005006a018b00cb002400830005006a007e004600540007003e0006000900b2018b0093007600150006009c007d00930024005400780006005c014900cf004d0074002900130007009800a4005100240015000500b800cb006b0013000400ce00cb004b0074002f0017000600cf003a001b0015000400c3018a01690083000400c800e3018a00cb0004022d01dd0128015a003e000500c8007e005400230009003a0006
def p32_39 : List (List ℕ) := unbox10 32 0x19a000b00cc00bd00020005019a0054000e003a00c900070006000e0040006e0001000b003a0006007d005900420005000e0005022900b800a400cb003e0005005b00170054003700330000000600a100170078004500010005007800a4002c00020004000500cc00c900170054005e000500320078000700a40051005e0006003a003f00ce007d0054000500cc00e3003a006a00590005000100cb0086005400780051000600cc007d005b005100120005003a00a4000100020004000500000141006f007b00c90005007e00cc00c2000500040002007d005b0051003e0005007b003e001e000b0000000500830002000b00450054003f0006000500cb0047000e006a0040000b0007005c0090003a00050040003b0002000700ce0141002e0012000400290017000700cc0005002c0033006a00040006022901cb00ce0017000400cb00c9007e000e000400cb005e000000050007000500cc006300a100ce000e000500ce00cb006a00370059000500fa00c9006a005c003f000500cc00a400c900e9000e000500c9006f00cb004200020005
def p32_40 : List (List ℕ) := unbox10 30 0x12d00b3002500c9000400c9006b0009004b00c80005014e0042004e007c0010000500c3014c00cc012900c8000500c800b000b80025003a0005000900cc009d003a0059000500cf00cc00a200b000c80005006e00c800c9005b00750046000600c90106009c00a500cc00050149001600c9007e000e00050229003a00c7007e006f00070006014800a100c8007c007e000500ad00a2014800c9006e0005027600fa00c3007c00b80005001000c800c90075005d00460006004e00c800a1009c00420005012d00a60059004e0016001000060025007c00a200b000b300cc000600c8014e006f00cf0098000500c900cf0025002c0004007e00460143007100770010000600c900c300a1006a0042004b00060059006e00160042003a0009000601400148004c0075005d00120006000e012900b800a6009800250006014e00e3014a027901290005014a003a006b007e004600070006000900c900590042004500070006010600cf007100a2010f000500e700cc00cf00a60004
def p32_41 : List (List ℕ) := unbox10 29 0xce004d0007005900230042000600c900060063004b00100005004d00a7014f00e600050023000600cc00870059005d00020005005e014f012000a2000900260006002300c900cb004e0059000500c9002600320025004700050055014f0005002300450005002600f40032004e00450015000600cb008700ce00450004014f00bd0098009700200044000600a200b60089000300cc00090006014a00020020005000040037001000cc004800000005000600b8004d0032005000000006014f001e009d004e0006000501e800a0008700cc0002000500f1002600c900b80004000c00c900500015000400550041003200150010000500a000250082006600260005004800a500cb0044002000020006004d00060007002500410003000600c9009800450042000c0009000601e80025009800ce00030005000500cb00250020005e000500cb005e000000050007000500ce006600c9000c004e00050055000600260023001b0005
def p32_42 : List (List ℕ) := unbox10 33 0x275016e00b8019f012c005900060229002600ca00090004022900550023012c0027000500cb0093000300d7008200830006027800c8008200460078005e000600ca00cc0026005a0004005e002600ca0023000d000500270095003e000d0032000f0066000700a40055011200a800ce0054000600ce00c8008700700004008700b60032000d000700050050005d000b00670046000500660058008200230054002700060087008200460078005e0005011200d7009500c80059000500550054005a004d000f00580070000700b100920049002600070005008200b500090054007800050023005e0009000b00260017000600ca0095003a008700320055000600b200270059007a00ca0005001e0050003a007a000f0074005c0007002700090087007a005a0005006f0066007800580059000500cc000300a800cb0083000500ce004d00070059002300420006022900b800a400cb003e00050023004d0083004b001e005e0006005400c80083004d005c0074000600c800e3018a00cb0004018a00cc00cb00c80004014d00370087007a0082000500a0000f0066005900170005
def p32_43 : List (List ℕ) := unbox10 34 0x1db0223023c024001890005018f01060271005400210005005500070009003e0059004f000600c7026b018c00a5004c000900060055017000a7014c00cc00cb0006007500f000cb00b300280005000e00070009003e00590042000601850240014e0144014a000500d400ff004f00cc003e007800060075018800a7007e000a0005007c003e00a5006f004f000a0006005400070009003e00590042004f000700fe00cc00d8000300b70005014e00b800ff00d6017200d4000900070059018800c7007c009d00050009003e0055004e0003000500b700b60075002800cc0007000600cc006f00980048004200090006014e015c00c700dc00a9009d00070007014400a900b7001000cc005b0006000e000900b50078004f0005005500a50075005400780005018d014c007c00a500540005014e0042004e007c0010000500b5005b007c005400210005018d005400b20055004f0005014a00b200d00003000a0010000600d00189007e00b300cc00050054017000a7014c00cc00cb000600cb026b018c00a5004c00050189014c014e00c7000400a5007c00b50059004e0005018d00fe015400cb00780010000600a500e60222014500cc00cb0006
def p32_44 : List (List ℕ) := unbox10 27 0x19b0241028200b700c90005027c019b022e014800040245016e00c90021011c000a0006010202650148004e012c00050262002100b0002500c90005022e001600cd00210004016e0010014800b7002500cd00060275016e00b8019f012c00590006018202550012024100210005019b0014010600b40123000e00060286018b005400b400b001280006003e0265014800b3012c000500b400b8018f001200040128027900cd005400b300c90006014c003a00b4002100c900050054016e018f0012003a000501480117001200cd005d000a000602450016018b012c0025000502860050002100bc01480005022a00b4011300250182000502820271018200b7018f00050250015400b00025003a00cd0006018f01060271005400210005014c000a018b014800c90005014c00590186002100b00005022a010600cd00c900590005012800b30148001400120005
def p32_45 : List (List ℕ) := unbox10 33 0xcc004b00a300ff0149005500060148012d005500c80004005401880172000d00e700c90006027d018d00a2024b014c009c000600c9009d004b005000510008000600a70099027d00e600c8000500cd012c0148014d0098004a000600c9006f014900540008000502660189000d020d00cc00c9000600cd00c8014d0188014900050278023f014d00c801490005025a00a300cd014c00c90005027d018800cc017300c80005014800cd0209005000510005006e0189020d00cc00c90005014d018c00e300fe023d000500cd0148009800fa006f00a6005000070051018d0008020800cc000500c80149020d023a014c000500c9012c0148014d0098004a006f000700a6024e0009023900c800500006014d00cd005000510004018900e2000c020c00c8005100060149012d0055020c00c800050148024a00cc0009006a0005000d00fb0099004a00cd0008000602830208020d0009014d00050282004b0149023a014c0005014800e600cd01490004027d00cc023800cd006f00050148024e023900c800500005014c004f014d00c900a7004e0006024a014d00e200c90004
def p32_46 : List (List ℕ) := unbox10 37 0x49003400780027000d003b00060068005000cf006e0046000500d3001c00ca00c00058004f00000007014a0051003c004500270012000600680004005100160035000500d30128007c00510080000500ac00580003006e00230005000f014800a000ca002700120006004d00ba004b00700058003d0006000200270045000300090005005000680046003c00070005005000780027000d003b002f000600ca003a0033005c003d000500070027005100640046000500c0000000e700db00ca0050000600cf003a0058001a001f00160006000d000300a4005c001c00020006014800c000f100090000000200060013006e00070016003b00020006000d005100b5003a00030005003d00b5003c0045002700120006007800620035003b0042001f001200070051004900b900500013005e000900070074003b002500510016001f00060027007e0088005a0009000500cf003c0077003400020013000600aa003300130023001200510006001a00ba004b0070003d00050148003d001c00a400510005014a007d003d0050000000050004005100c00023001600050046000700090058002300020006000200b8014e002500090005008000cf006e0007004d00050051007000350033000f005000060027000300ca0065014900050042003b00630015001200030006
def p32_47 : List (List ℕ) := unbox10 32 0x243018e00ba0050002500800006012d00b3002500c90004009d00030025005d000d004600070007006500c5005b000d000b0005004b00cf009b014700560005000b006e00ee0068000d004c00460007001900c5005b009d000b0003000600c30050000d0023000b0005001b01460007005000010005007100cf006e002c000d000500c3018800860023003c0005014c018d0007007a000e0005005000b5012d00fd00cf0068009d000700ba00cf00c9005b000300050068014c00100050003a00050080002c00b100c900030005006e005600030050003a0005012b00c901400050014e004d0006012d0068000e004b00080005009d012b00a400ba0007003a0006022a001000ba003c00a200c50006007a00c90068000b00010005008600e800b70016004000050006004000030025000d00460007000600b10056002300ee001600050240014c012b014800560005005000680046003c000700050148009b0086001b004a0001000601480121000300a200c50005008000cf006e0007004d0005004a00b5007a0046000d000500c9000b0008009d00500005
def p32_48 : List (List ℕ) := unbox10 32 0x2420149019f01e8022e018a00060086008300ce0084007c001700060086007100830058006d00050022019800ce00a1000400cf01980014008400c70008000600af00c7009b001400840008000600ce00cf0073006d000e0005000100ce00a2003d0004000600b70084004e0059000c000600140085000800840059000e0006005900b300060043004c00220013000700fb00cf0076000e0064004c0006009b001200dd0083008600840006004e0017003700ce006a005900120007009b018b00a800b000060005000100b3007c009d0082001400060050008500140031007500170006003a006f003400060017000c0006000800a8006a0050003f000600170007004c003f003500820014000500b0008500af001300750008000600f7001700ce006a00590012000600ab00220050007c0064003a000600ec00310013006a0073001200060059007c0093003f005000580006006f000100830022004e000c00060006005900570058000800010006008b018a003a00e000ce00820006010600cf007100a2010f0005007c014900c7008300850005009d00cf00a2006d0050000500500083000c00580004
def p32_49 : List (List ℕ) := unbox10 36 0x12900850017007e008600020006022f003d01c2012900850005006b00ba00cf00c500af00010006003b003000580021004000010006003b00a1008000470004007b005800fa0043003f00170006001200ba004a00cf00c500af00010007001700b7000500ee003800010006009f016b0084005b00380005005400c7005b004c007e002c0006004c00890022003600cf006b003e0007000101c200ca004a002c00120006009d00ca0021000500570005005400070066001e001700210038000700a9006600380085007b002200570007024300ce00bf007d00a1000500a8002200cf003e0012000500cf006b00a800540085000200060057009d0084004c0005004a0007000701ea019a00840184012e003e00120007012e0002006a003b000400670036004c003f003d002c0006009f00220019003b0021003e0006002200120017000500400001000600fa0047001e0043007b003f0006008500170007004300010005009d00b700e300210001000500ec00ce00af005400210001000600cf0002004c007d0043003d00060021007d00ce00bd003b0054000600ca00020085002100380005004c007b0062000100070005004c00cf0040005700540005008d0036005d006b00540022003b000700c7009f00840098004a00120006001700c500610005001f0005
def p32_50 : List (List ℕ) := unbox10 30 0x12e003b009c003d00060005012d00b4008000c900230005002400570065006300620032003d003a0008024900800083007b007e00820006003800d10021002300c50005000600a80063005b005c00050040000600fc001000210024003d0005003b0063005b005c0002004000010007028000d50072004300d10006000600d0006e003200860024005c000602490085003100a80023003e0006024202300083018e003d0005004000300005003e0062001300060198005400b400830024003b0006004300b40014003a0006003b000600240001001300210040000500060083000600ca0025003e0005006d018e0038003c004000140006019c00aa00a600ca00d10005001400f700270057007b003d0006027a012e00630242003e000500a20058002500240023003c0006012d00b3002500c9000400ca00c9006d0249006a0005012e0002006a003b000400ca00020085002100380005007b00ce00320023005400050080027d0036007b008300860006018a00e4008400270021003e0006005000130031005700010005
def p32_51 : List (List ℕ) := unbox10 37 0xc90226003c002300ce003a00060242018e00c500a100ce00c900060243018e00ba00500025008000060242018e00ba0050002500800006001001e800e300c500c900ce0006004e019a000e002500c9000700060128019a000e002500c90007000600e0018e00b80025000400e4014c001600ce00120005022b00a600c900250080000500100023022a00e0000e003c004a0012000800a20023014900a60004018a00a201020050004e003a0006014c002100e000c9002300050242019a005d0128002500650006018b0184018e00e700c90005012c018a004a00b40057014c00c90007019800860128018b002100800006005d019a00b000c900c2000500e0014c001600ce0004018a003a00a6003c000e0005027a019a00b000a200c200050057018f00210128003a0012000601c401e800210063012c0007000601e800b0007e00980012000502750177024600fc00a60149000600af014c00ab00b4003c00c900590007003a022b0149019f01e8022e0006005701860149005000a6009c0006019a00c500ce005000e000a1009c0007014900e0007e004e002c00160006014900ce009800230059000502420149019f01e8022e018a000600b400b8018f0012000402450016018b012c00250005022200bc00b400c900210005014c00590186002100b00005
def p32_52 : List (List ℕ) := unbox10 31 0xc600eb00490015007e000200060030004b0084002700540052000602400084007800c8005200050248007a0083007b0082000500c000c80036008300230082000600c0007a00ce002500020005008000eb003400490015007e0002000700bc00d000ce00c8004d0023004b00070082005a00490004005000130006018c008c00ce008100040005014800db005200c8007b00850006001a00ca01c100bf001c004f005e00070248018c00ce00ca00040009005400820078005200050080007e0004007b00c00081000600e100b800340080005a008100060009001500360083002300820006008200ed0027001a0054007b005c00070009012600780027000000150006007b014e0084007800c8000500e100ce00ca007a00ba0005026000ce000200d10009000500e900ba001300b80081000500c800ca0013008100020005024000ce00ca007a00ba00050009014800d6007e00c8004f000600820084008000540052000f0006000200b8014e002500090005024d014e00c2005000ed00c8000600c00081000f0050005e000500eb00ce007a00ca00270005
def p32_53 : List (List ℕ) := unbox10 27 0x22102410014022800bc00800006018902450247012c00040242018d0086012e00100005022c022a00820080000401d50240018f001201280080000600b8027a01d702470243008000060240018d022100be013600ba00060084027c012a022c008000050228022a0134008000040242023a0109018f001200100006027e00bc022e0082000401d7018f0228001000120005022c027a022e00160004027800be00820245024100860006027e022c027c012e0243000501db0223023c02400189000502700223023c02400189000500840177010b02230189001400060242022c0082012a00b800050274027e027601710265018b0006012e0177027a0132022e001600060223018d00ba0171001000050244018900da0175001600050221018f008f01280086008000060228027a024502470004022e027c018f02230242018b0006012a017302610247018b0005
def pack32 : List (List (List ℕ)) := [p32_0, p32_1, p32_2, p32_3, p32_4, p32_5, p32_6, p32_7, p32_8, p32_9, p32_10, p32_11, p32_12, p32_13, p32_14, p32_15, p32_16, p32_17, p32_18, p32_19, p32_20, p32_21, p32_22, p32_23, p32_24, p32_25, p32_26, p32_27, p32_28, p32_29, p32_30, p32_31, p32_32, p32_33, p32_34, p32_35, p32_36, p32_37, p32_38, p32_39, p32_40, p32_41, p32_42, p32_43, p32_44, p32_45, p32_46, p32_47, p32_48, p32_49, p32_50, p32_51, p32_52, p32_53]
theorem length32 : pack32.length = reps3.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open EflAux0297 (unbox10)
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p22_0 : List (List ℕ) := unbox10 20 0x2760275027002690241018e018b01890008027602730270026902470242018800070273024001f10180014f014800cc00a8000802720266025b018c00af009500740007024f0247019d0155014e014d0093007300080276027302500248015f00620006024d02480228022301d70150014b0149012e00de0055000b0270025b0249018a014e00c5004d000702730271018b015000ed00920059002d0008022f022a014d0148012d01280105010000ce0081001b000b0271024c024a022500cd0097007100170008027402720269024a02490150001500070276018901880185014c00a9006f0012000802750274014f014e01480109001100070277027402720271026b022d000f000702760271014e012e010100c800130011000b000902760270022f018f00ad00ac000600070261020c01890130012f009100800041003d001d0004000b024c024101d7014a00ce00c800020007024d01c10170014c0149011600df00cf00110002000a
def p22_1 : List (List ℕ) := unbox10 18 0x2860282028102720271000502870283028002730270000502860282027d02720263022e022900070285027c027a01b3014d014b01320007027a027402730266016c0141010300cc000802830280026900e600dd00970006028702820281027c0272009500060287027d0277027500b400950006028602850283028002730094000602820273020a01d300760005028602810279014c00cb005d00060283027c027502700245024100270007028102750274027101a900ec00240007028302820281014e0096003a0015000702800270024b0189005e0011000602760271024f018b014f00c8000d000a00080280027e0272025001db0118008200060008027702760245020901d8018300d300a500000009
def p22_2 : List (List ℕ) := unbox10 19 0x287028602830282024b024a0249000702860285028102730245014e00060287028001ec01990155014d00fd0007027602730246024201c2014d00c900070282027c0277027602720150011600bc000802850283024d018c00d500c900aa000702820281027a012c00c30095000602860281027e027a022900930006028102720263024101ef00cf008200070283027e022a016900d000ad00ac007a006f000902860285028202700246005900060283028202810280024800450006027702760188016e00cd009100710060003d003c000a0276027402600249005900250006028502830282027a00d90069002400070287028602810280026b001f00190007027e02720231016f00cb00860010000702850281027d024a017300080006028502800270024a00cd005d00010007
def p22_3 : List (List ℕ) := unbox10 21 0x27b02790276027102410148012800070287028502830248018e014a00cf000702870281027d02740265014c00ce000702830281027800cf00cd0005028702830281027b026b014e00cb0007028302730271024d014800c9000602870285027c00cb00c90005028502830281027d014c00cc00c80007027d0272025a012b00d300cb00c100aa000802770276024c024a018e0183009f00070281027b02780273027000850006028302720249020c00a80083000602810270024b020e00aa00810006027b027401c7014d011f00fb007000070283027d02720271007600700006028502700247014900a80070006d000702870279027601c500f9005800060283027d0275024a0243014800ae003d000802850272024200e000bb00a500790050003b000902870272020c01dc00cc007b001e000c00080281027d0277024a00fe001700040007
def p22_4 : List (List ℕ) := unbox10 20 0x2850272024a024301ee01d90186000702830282025a02360230013e013300e6000802820273019c016a01430122009700070285028302820278024b0130007e000702730272024a014d00fa00f800e1005000080285027d027a024b0236012f007d003b000802850283028201800174003500060285027b027401830033000502850283027b024d012900d50030000702850279024a0244014b010a0079002c0008027e02790183016c00e100b300a7006d00280009027c023d022f00ad00a7009c0032002400080285028302360229014c0134001900070278018800ea00aa00910090007a006c001c0019000a027e0272024c014c0032001800060275026701dc01cb00ff006b001600100008028202720243014d012400a3001500100008028302820278024c0243023a0026000a0008027302230222014d014b00cd00ca006e000800090273024b01cb01a0016b01450130007e0051001f0004000b
def p22_5 : List (List ℕ) := unbox10 23 0x287028602830282024e024a024900070273024c024b024802360228016b01470008028702790272024c023f00f60006028702860283024c014a012f00cb0007027d02720266024e018900f700cb000702860283027c02730270024400ca0007028302820272024001b7009800060282026002360189014a00cd009b0095000802830282024d024b024800940006028202730248023d01ec008f000602860282027d024d01b5014a0074000702750270024e0247005e000502720271024900ab00a6007f007a005e00080283027802740272016900a4003d0007027202690244024301b5019c019a0078003c0009027001d801480147013e0129005f003a00080286027502440227020c01d50034000702820244020d01d901d8014a00330007028202780273024200cb00320006027c024f0246024300cd007c007b006d003200090287028202750249016a00a60021000702780271027001d900d00051002d00150008028702860272024e0229014b002d00050008
def p22_6 : List (List ℕ) := unbox10 23 0x2870283025b0248018f018200060286028502820263014d01480140000702870283027b024901b50114000602870286027a024c01aa014c00d2000702860283027c024301b2015f00cf0007028702820271020a01ea01dc01ca00ab000802860285027a018300ce009b0006028201c501b5016f01470119007800070283027d024c01c4011600e1005d00070287027a0262018f013300d000780059000802850282025b018e0157013300e40052000802850283027c0270018e003500060282027c020c01b4012a012500be0035000802830270014c014a00b3002600060285024c022b020d014a013200e40030001500090286027a01cb014a01490136004100130008027a0249023a01ea01cb01b30117008000220012000a0270024c014c014b01180080000f0007027c023d014d014b007300470023000d00080286027b027a0271020a01320078000a0008028502830282024600cf000700060286027e023a0145007a0012000d0005000802870285027b024700a3000c00050007
def p22_7 : List (List ℕ) := unbox10 21 0x283027e027b0273027000dc000602830261025a015f014c00cf000602860285028302790270018e00ca00070286027b0279027402660241014800c70008028702860285014a0149014200a1000702860285027a02730181009b0006027a025b023000f600ec00cf00c300a6007e0009027301b5016c011d011000f800a60081007c0009024d024a022e014b012d009c0080005f00480009027a02700246014d014a012300cc003600080283027e0266010100f200cc0036000702870271024a0247016e0105003200070267024d014d0148012d0128010500ce008d0031000a02870279027201b4004600300006027902720270016f00b1003100300007027a02740273016e014c00ad006f002b000802850283016f0169014d014b00d4007a00280009028702850148014300de00b1005f004900280009028702860283024801b201100018000702850272025a02440184003600230018000802850273022f0228014d00ff0018000c0008
def p22_8 : List (List ℕ) := unbox10 22 0x283027e027b0273027001d700060287028502830282024801d70006028702860248020d0141012e00060286028502730245011400d300b700070285027b02700240013300970006028702820279024e00ce0090007c000702750270024b01c501890044000602850282024100b20095004200060282027e0275024500b70096003b0007028302620189016d00a3004a003400070285027b02700044003400320006028702860282024e024d01b30031000702750272026001c5016a007e00440034002f0009028602850279027000ca002c0006028302450209019d014500d000b7002a000802850282027b0275027200ce002700070270024b0231011d00ca00b7007b00370027000902860282024d022b0141012200cf00240008027e02480244019a016c009d007300180008027902730188016b016a00fc00db00c5005f0014000a02850279025a024b0209009d000d0007028602830273024f010200ce00030007
def p22_9 : List (List ℕ) := unbox10 19 0x287028502830282024801d7000602870282027902710250024e00cb000702860285028302790270018e00ca000702860282027e0248024700ff00ca00070285027b02740271012600d000ae000702830282027b027501d801cb00b0009b000802450242018a0189014b00cb00c50098000802870286024f02490242009000060275024b024901ca019800b4005100070285028202630249015700b40072004300080282027e0275024500b70096003b000702750270024b016c00d300ca003700070282027c02720270005f00350006028302720249022b00cd0038003200070287027402720263024b014d0036003200080278027101d8015800ea00b7005c0038003000090285024d024b023a0228019a007f0024000802700221016a010300cf00750069003b003900360007000b0285027c0278024001e80158014b001600050009
def p22_10 : List (List ℕ) := unbox10 19 0x287028602830275024f024c01b200070282027c027502720260012600e0000702870282027d0243018e018000ce00070282027a02780275025a023000cc0007028602780270024d0245018800f900cc00080283027b022901dc00ce00cc0006027c027b0249023c0229022100c7000702870286025a024e014400e700b600070287028302820271024b024800760007027d0278022901880186016900c100bf007f0056000a028702860282027200b90085006d0052000802860283027b0278017500ca00a50048000802700242022901ed018600ce00cb0043000802720270014000ce00cb00870050003b00080286027b027001690145009c007f0046003b002b000a02600245020a01ef016f012900e000220008027c027b024300db00cb00570053004c0024000c000a0283027c0244023a019b0142014000b300b1006e000a000b02720249023d0236022b01ea01c9014a00060009
def p22_11 : List (List ℕ) := unbox10 21 0x286028502810276027500050287028302800273027000050287028602830282024b024a0249000702860282028002740273022d0189000702860285028102730245014e000602850282028102770241014a00060285028302670240022a00920006028302720249012c0092008300060286028502820270024600590006028502750272018f00b6006d0054000702850262026102470149012800690054000802820281027100cc003b000502830280027300ce0039000502820281027200cf0038000502860280018b00cd0093004a003a0033000802870280022101c4019b00350032000702750272024a00ca00ac00a1005b003100080287028002700245009a003200310007028302810243022e01c500920034002b0008028302810277027100cd001c00060276027302500248006200020006
def p22_12 : List (List ℕ) := unbox10 21 0x2850281028002770273024802450007028502830281024e0188011c000602810280024e023c0180017600cc0007028002770271025a011300f200cb000702830282024c020a0145014000b2000702830282024d024b0248009400060280025b0231018a0130012900cf00a900930009028302810274027300cf008800060273025a0248022c022a0080005f005d00080283028202800273014800560006028702820277018a015500cb0050000701af019d018c0154013400e600b20095004a000902820281027100cc003b00050287027402660247019d018d00370007028102770271024d014800f600880037000802850283028100cf0086003500060283019c018a014d014801340114003100080273020d0198018d018c00ab00900072001700090274024e023c01c401b500cb00bd008100370007000a0285028202460209002800070006028302820247012800fd00040006
def p22_13 : List (List ℕ) := unbox10 21 0x283028102750270024b018d000602850281024e01ec01880186014d00070275027402730271020c018f00f500070287028502830248018e014a00cf0007028702850281024a018c014800cd0007028702850272024e024700fa00cb000702760274022b0226020e018a015500cf00a80009027002480241022f014d0148012800ae0081000902830270024201b000e5009d0066000702770270024a023a0220018800c90060000802870272024e018e01530072006000070133012a00cc00c9009c0085006c005400080281027702410224014a00ce00850050000802850283027200ce00c900c0004900070277027402720271026b022d000f00070287028302480221011000ca000e00070276027002690148011400f900ae000d0008027402730174014b014a012a00ca00080008024300cd00cb00c900c8000c000400070276027302500248006200020006028302650241012c0107009a0069004500000009
def p22_14 : List (List ℕ) := unbox10 19 0x287028302800273027000050287028602830281024c01d300060279027202550249023101ec0148012a012900090287028602810280014a010b00060283027c0270026001e9014100ce0007028302810280024801c900d70090000702870283024801cf013400790006027b0264024c0248022d00b400a200790008027b0270022a018800cd0092007100070272022e018e0180017200cc006f006e00080281027a01d90120010a00d900b50093008d004b000a0238014e014b00e800c400be00bc006b0059003e000a02860280027902700058003a00060283027d0272011f008400380006027e0249022a01db014b00ea00370007028702800274018e00ce00ad003000070280027e022201d701b501b2014e00dd00810030000a022a01b70121012000cc00b70032001a000802810279018900f9009b008a0071003500110009
def p22_15 : List (List ℕ) := unbox10 21 0x287028302800273027000050283027e027b0273027001d7000602760273024f024d0247018b00060287028602810280024c014b0006028602850281027302450120000602860283027702760249014a00cc0007028002780273016f00f600f300ba000702870281027a022e016d0149013f00bd00930009028502800270024f009300910006028502810280024d023600a8007d000702450228018f013600d500cb00ad0086007d0009028702860283024f024c024b007b000702870246022d007f005b0056000602810270024b014a00810036000602760270026901b4012f00cf00910034000802830276022801d7014f014a008a0033000802850281024e018f00cb0031000602860281022e019c003b00310006028702850260022001b000c9003300310008028602830247023a01d8012300f700340023000902810278024f014d012300100006
def p22_16 : List (List ℕ) := unbox10 22 0x2870286027d0279024f02430230000702850280027e0273024f024001cb00070286028502760275014e000502740271024f024d018d014d000602870280027d0270020a014e00fd000702870285027b0276014a00e200060286028502820263014000db0006028702860280027c024600cb0006027d027c02720239019a014c00cb0007027502730269022c022a01af012000bf00080286028502800275012000bd000602860277027102660243011d00cf00b5000802790274022801d8018f00ca00c300b400080282027c024f022901ee014f00ea00ac0008028502800271026000f700c9009a005300080286027702740240014f004000060282027c027702760274018d003900070285027b02750271022e012d00ac002600080287028202710267023001e8003b00240008027d0276022d01af00e100cd002000070287028602800243022f0002000602850282028002640098000200000007
def p22_17 : List (List ℕ) := unbox10 22 0x2790273027001dd018f018a01830172000802820279027402630230022d022b00e6000802870282027302710265022e00d900070281027a02770262022b013a00d30007028702820281027d0274018a00ce0007028102780270014a00cf0091000602750270025a023d012400c600ad00900008028102790276027300b3007400720007028102730263019f0169012600ac006e00080282024e014e011300ed00cc00960062000802820281022c012c00b90095005f000702790276027000f000d100c900ad009d005d00090276018b0185014800fb00fa00c8006b004a0009027602670183014300ce00cc00b5003a000802810277020a014c00b8007b003200070287018c0120010a00e9005f002500070278020d01cb018b0170016d00cb00760015000902870278027500b000630022001400070278027602670229013f00b2007c00120008027a0275023a012d00cb003200100007027d027101b30136012500b2007400020008028202740263022e011e005f002400000008
def p22_18 : List (List ℕ) := unbox10 21 0x2850282028102720271000502870283028102800275014a00060280027c0271023d014d011f0006028702850282027b023c0209011800070283027a02720271022901160006028702820281027c0272009500060278018f018c014c00e300c8009d007800080281027502710260011200590006027702740272026b0181014c0050000702750274026b024101ec0158014c010600400009028502810278024100d600cc003e0007028702820280027600ce00b70032000702720265015a014e010300b2007a00320008028502820281010a00c8002f00060280027b027102410078002e0006028302720271026500cc0026000602820278018800cc00cb00200016000702800260018900ce00c900170015000702870283028001d9014f00ca000e00070283028202800276014d00f5005d000e00080272024001d9014c00b70083005800070008
def p22_19 : List (List ℕ) := unbox10 23 0x2860282028002790271024e0006027402720271026b024e0245018a00070282027802620261016900cb00ca0007028002790228020900d300ac00990007027b027902760275027100c90097000702860280027a02610245022c00960007027502410147011700dd00cf00960007027e027802700263022b00ca0089008200080280027b027102410132007800060282027a0270025b022e00d2007100070286027a02790274013200cd005d00070286027b012700cb00c90090005b0007028602820280027200ce003b0006020901480127011000cb00c900b80037000802750274023001ec01b3016f007c005500320026000a0280027c0276027201e8016e001400070282027e0271024e01020014000602790272024a01d801d700d100bc0066005f0014000a0280027a02790184014c00b30093001200080280027e0274016d0099009000870012000802780270024a022800f400cf008300100008028201d7018b011400fe00f400ca009000160002000a0286027a020a01750096001200020007
def p22_20 : List (List ℕ) := unbox10 22 0x28702830280027302700005028602850282027e0263025b00060281027e027c0260025b018c00fb0007028302800270020900f50005028702850283027e0273022f00d5000702870282027a012d012800d100ce00070285028102690267024e00cc0006028102740273027001b200f100cc0007027302700244014f014c00ca0006028602850280027a0273018d00c9000702870285027400fb00c900050283027c0270024e0245007900060286028302820277014f006f000602850282028102770241005e00060286028202800267022c0228005e0007028702800278014d00ca005c0006028602850281026600c800580006028702800189011600a0006b003f000702860278024a016b00c900b30058003f000802820244016f012800cc00a4002400070281027e027c0279018d00cd00c8002b001300090280027e02700262024f00a400060007
def p22_21 : List (List ℕ) := unbox10 20 0x28502830282028102770148000602830245022d01af0181015500cf00070282027e0243018a014e014a00bf000702830279022f01b5018000c600a20089007a000902870281022d022b007500720006028302810243022c018000ad005100070273026901b5019c018600f600cf007500650045000a0287028302710248014c00d30035000702850245022101cc016d00ee005b003300080282027502730262022701300032000702870248024501b3018b00f100aa003400210009028702730264022c00ac005e003500140008027902640237016b0143012b00ee00c500b3008e005a0013000c0281023f023102290209017300dc00cc005f0012000a02830237014300e100ba00b3007700590009000902810277019b00cf00a40096007400370007000902780243022b0229022001a0017600060008022a01cb018e011c00c9005d005b004c000600090285022d019a018d01320125011f0032000400090275022b0128012400ad0042003a001600130000000a
def p22_22 : List (List ℕ) := unbox10 22 0x2870282027d027502710245024201e800080281027d02710249012500f7000602820280027e024501d700ce0006028702820281027d0274018a00ce0007028102650243023a022e019c015400be00ad00090287028102800250012500f400a6000702820280027e027101c4009f009b0007028001e901c2012700ca00950072000702800270024601c400ce00c900a6006f0008028102740243022a00f300ac006d0007028102710270019b00d30096005900070287028000fa008f003b003500060287028202630128012300a90085008300640031000a02820281027100f4009d002a0006028702820270024c01b300d100af002400080282028102800274024300a6002200070282027e02750147012e008b003400130008027e027d02740270024c02430073003800250012000a027001ee015f00f400f300ca000c000702870281027e027602460221007c000500080282026501db01d30169012c00d3007c006f0005000a027d0271016c012e00db00a6003000050008
def p22_23 : List (List ℕ) := unbox10 22 0x2870285027a027702740270000602820280027d02770273027000060280027e027101c40186016900cf000702870280027e0149010f00cc000602870282027a014f014900cb00930091000802820280027902760271019c014800810008027301d701d3010100b300a800a50081000802850270026401b2009100770006028702820280027400b20095007000070287028502700247013300a8006d000702850280027d0229014e00cb0073005f0008027702710260024902090061005f0007027d0270023c02370230020d019a014900e70057000a027a02740273027101ef0073003700070285028202630209018a00350006028502780265018d018c015c00d20074003a0033000a0282023a018c00cf00c9009b007000310008028202760273023d00b900b7001a00070287027a02790277024e00be00b9001500080270019d014e01490106008300580012000802790274020e018f014300fb003600100008027e02760273014300e600da00030007
def p22_24 : List (List ℕ) := unbox10 21 0x2830281027a02700240014c00060283028202700260024e02490148000702850281027a024e024c016d010700070282027a02780271012800d900060270024e0248023f02290122008000070285028302780264022900f30094008000080287028501f101a9014a0146007700700008028502830263022f01290092006b0007028302710260024e00dc00ba005e0007028502770249022e01450080003e000702870283027e024700d000ca0038000702850282026301740035000502810279022a01d300cb008100350007028702820249018f00f400ce007600310008027802770270019d018c00cf0084003100240009028502810271023d014500c8005d001f00080260023d014a00f300ca0096007e003c001700090282028102790277024201100013000702820281014a00920025001300060277024e02470240018f00ce000f00070287028202480246022e012b00cf00000008
def p22_25 : List (List ℕ) := unbox10 25 0x27602730270026902470242014a0007027a02730271022c022901cb01af012400080276027502730246014000f100e40007028102730270023a022c00ce00ca00070281025b024e0141013400c900b100070281027a02750274022a00b800860007027a024d01d701b301af00d100cb00ac00970080000a02750273027002490170009d006400070281024b0180014800cc00ac005a0007028102710260010000b2005900060249023c020900fd00cb00ca00b200a00057000902710246017300f600cc005f0046000702750242014400d300cc00c5003a000702760267024e01ea011f00d4009a0037000802810276027001c200db00800037002e00080271023001aa0169014d00cf0030002400080270025a014a00ce00bf00b7002200070270024e01b201440090008900220007024b02490153014a014800f6003b003600170009027602730267025a024c00350012000702810274026702480243010500c900040008028102730271024c00360002000602760271024e024800d600320002000702760274012400dc00ce005c000100070275027000cf00ca005f005a000400010008
def p22_26 : List (List ℕ) := unbox10 22 0x2820280027902730265024300060287028502830282024801d7000602870285027e02710260014f014e00070285027a0277024001a0014801260007027e0275025b01d701a0011e00d100070287028301ee018e015c0148011700d00008028702830282024b024800b000a5000702870280024b024802430097000602850283028202400239012d005f0007028702800278022f00f3005c00060282028002710240011700ca00a9005b0008028302800275024301dc00fd004b000702850280027602200198015800cc00ad003e0009028302730271024e005e00340006027902770271022d01d5014000f7005b0034000902830280027300ce0030000502780277019c007a0062005f005e00300008028702790276024d005a003000060285028202760249019c003200140007027802730250019f00d000860032001300080280016d014000ca00ac00820006000500080276027302500248006200020006
def p22_27 : List (List ℕ) := unbox10 23 0x287028502830282024801d70006028302800273027001d5000502870278027502700267024c01880007028202810273025b01740154000602800276027502390229019a014d00070282028002760270022e020900d20007028702830282024c024b023a00ce000702820280027d0277027000cc000602850280027d0273024c023d01c400c900080276027502700264023c00ce00ad00070283028102730270014a00a500060283027d0273026200b0005b0006028502830281027000f200ce0059000702830282028102420149004e00060239022901d7017600cf00bc00b4005d004a00090273022e018f018e00ed00d4004f003a000802870281027d0249022b011e0028000702850270025b024701ee014400d2007a0028000902760273024b0247011300a9000c00070282028102800264024c0247018e009a0009000902800279024b0243008000070006028702800273016c0149006b000500070282028102790277014a00d600030007
def p22_28 : List (List ℕ) := unbox10 21 0x28502810272026b0267024e0006028602820280027e0276022e022a000702830281027d0272024601af00060287028602810280014d00f5000602720270024f02480242011300d0000702870285027e00cb00c9000502820280027d027c024e024d024a00db00bd000902820281027e00cd00c500bb0006028102760270023c016900c900b800070286028502830280027000970006028102780270024f00cf0097000602830282024c024a024900950006027602740270024b02460242005b000702830282024a023a016900d7004c000702850282027a0278024700d8008300310008028602850282010d00cf0028000602850241022c016d013800e40024000702870282027c02720093007d001f00070286028302740238012100d300310007000802870281028002720244000500060281024e0246018d012800cf008f001200010009
def p22_29 : List (List ℕ) := unbox10 18 0x2870285028102780274024f00060287028602830282024e024d024a000702860282028002730246024400060287028602810280024d014d0006028502830281024e0188011c0006028602850283028002700097000602820281027e01c5014a0096000602870282027a0274018f00fa0093009200080286027c02790243010400c80090000702870283027902770242009a00900007028602780273024c024500d300a8008a000802850281027e0273024f024a01b0007b000802830282027d0243018f014a00a4007a000802460241018f018c00f500ac009e0064000802850277027400f7009400460006027a0274024e00f400d100cf00900059003b00090287027901990149010600a900a3005200380009028602850273012300f3008400110007
def p22_30 : List (List ℕ) := unbox10 23 0x2870283028002730270000502870283027c02720246022c0006028302810272027001ef000502830280027c0278027301d50006027e027702730272024d0249016e000702850281027302450241022c01eb014e00080272026002490240022d01ef01d3014f014a0009028502830281024e0188011c000602810274024e0243022c022a012100de00080287027402470245024001db016a00e600da0009027802770276022901d5019c018900d600080280027a02720270024e00d20006027b027802720237022e0188014200cb00c000090283027a023a01eb018b015c00b60007027c027b0276025a022a01ee018c00c400b6000902850281027a0270024000b5000602870280027e0243012e00dc005b00070280027e0273024e018d018000b60051000802870272024d02450208005f004c000702850283028002720270003a00060287027a02780276027400cc00b5003a0008027e024901ec014b012500cf0025001600080283027c0264024201040055003e00120008
def p22_31 : List (List ℕ) := unbox10 21 0x28702830280027302700005028602820281027702720270000602850283028202810277026200060287028602810280024d024b00060287028602830282024b024a0249000702850282028002790265020e01810007028702830281027d02750272014f0007028102780274020d0149014800060286027e027c02640185014800fa00070285025a024c023d0171014c012a00f900080283027e027c02730149012800ce00070280027e02710270025b024a019a00c900080273023a02090208014d012d00cd00980008027602740270024c022f017500c50098000802850280027a024e00c9006c000602850282027b0274027300fd00fa005500080286027802770274009f004c00060286027a02790275024d019800440007028602830276024900cc0041000602760275027302700269022f000d0007028502810279024a017300e2000c0007
def pack22 : List (List (List ℕ)) := [p22_0, p22_1, p22_2, p22_3, p22_4, p22_5, p22_6, p22_7, p22_8, p22_9, p22_10, p22_11, p22_12, p22_13, p22_14, p22_15, p22_16, p22_17, p22_18, p22_19, p22_20, p22_21, p22_22, p22_23, p22_24, p22_25, p22_26, p22_27, p22_28, p22_29, p22_30, p22_31]
theorem length22 : pack22.length = reps2.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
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

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_0_0_8 : part kit data 3 0 0 [3, 12, 96, 384] (win p43_0 0 8) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_0 : [[3, 12, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_0) (n:=8) (by decide +kernel) block4300_0_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_0Unit : (win reps4 0 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 0 1 = [[3, 12, 96, 384]] by decide +kernel]
  exact head4300_0
theorem block4300_1_0_8 : part kit data 3 0 0 [3, 20, 72, 384] (win p43_1 0 8) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_1 : [[3, 20, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_1) (n:=8) (by decide +kernel) block4300_1_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_1Unit : (win reps4 1 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 1 1 = [[3, 20, 72, 384]] by decide +kernel]
  exact head4300_1
theorem block4300_2_0_9 : part kit data 3 0 0 [3, 20, 96, 384] (win p43_2 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_2 : [[3, 20, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_2) (n:=9) (by decide +kernel) block4300_2_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_2Unit : (win reps4 2 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 2 1 = [[3, 20, 96, 384]] by decide +kernel]
  exact head4300_2
theorem block4300_3_0_9 : part kit data 3 0 0 [3, 36, 72, 384] (win p43_3 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_3 : [[3, 36, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_3) (n:=9) (by decide +kernel) block4300_3_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_3Unit : (win reps4 3 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 3 1 = [[3, 36, 72, 384]] by decide +kernel]
  exact head4300_3
theorem block4300_4_0_10 : part kit data 3 0 0 [5, 10, 96, 384] (win p43_4 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_4 : [[5, 10, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_4) (n:=10) (by decide +kernel) block4300_4_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_4Unit : (win reps4 4 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 4 1 = [[5, 10, 96, 384]] by decide +kernel]
  exact head4300_4
theorem block4300_5_0_8 : part kit data 3 0 0 [5, 18, 72, 384] (win p43_5 0 8) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_5 : [[5, 18, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_5) (n:=8) (by decide +kernel) block4300_5_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_5Unit : (win reps4 5 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 5 1 = [[5, 18, 72, 384]] by decide +kernel]
  exact head4300_5
theorem block4300_6_0_9 : part kit data 3 0 0 [5, 18, 96, 384] (win p43_6 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_6 : [[5, 18, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_6) (n:=9) (by decide +kernel) block4300_6_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_6Unit : (win reps4 6 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 6 1 = [[5, 18, 96, 384]] by decide +kernel]
  exact head4300_6
theorem block4300_7_0_9 : part kit data 3 0 0 [5, 24, 34, 384] (win p43_7 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_7 : [[5, 24, 34, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_7) (n:=9) (by decide +kernel) block4300_7_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_7Unit : (win reps4 7 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 7 1 = [[5, 24, 34, 384]] by decide +kernel]
  exact head4300_7

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_8_0_10 : part kit data 3 0 0 [5, 24, 66, 384] (win p43_8 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_8 : [[5, 24, 66, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_8) (n:=10) (by decide +kernel) block4300_8_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_8Unit : (win reps4 8 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 8 1 = [[5, 24, 66, 384]] by decide +kernel]
  exact head4300_8
theorem block4300_9_0_9 : part kit data 3 0 0 [5, 24, 96, 384] (win p43_9 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_9 : [[5, 24, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_9) (n:=9) (by decide +kernel) block4300_9_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_9Unit : (win reps4 9 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 9 1 = [[5, 24, 96, 384]] by decide +kernel]
  exact head4300_9
theorem block4300_10_0_8 : part kit data 3 0 0 [5, 34, 72, 384] (win p43_10 0 8) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_10 : [[5, 34, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_10) (n:=8) (by decide +kernel) block4300_10_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_10Unit : (win reps4 10 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 10 1 = [[5, 34, 72, 384]] by decide +kernel]
  exact head4300_10
theorem block4300_11_0_10 : part kit data 3 0 0 [12, 17, 34, 384] (win p43_11 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_11 : [[12, 17, 34, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_11) (n:=10) (by decide +kernel) block4300_11_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_11Unit : (win reps4 11 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 11 1 = [[12, 17, 34, 384]] by decide +kernel]
  exact head4300_11
theorem block4300_12_0_8 : part kit data 3 0 0 [12, 17, 96, 384] (win p43_12 0 8) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_12 : [[12, 17, 96, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_12) (n:=8) (by decide +kernel) block4300_12_0_8) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_12Unit : (win reps4 12 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 12 1 = [[12, 17, 96, 384]] by decide +kernel]
  exact head4300_12
theorem block4300_13_0_9 : part kit data 3 0 0 [12, 33, 66, 384] (win p43_13 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_13 : [[12, 33, 66, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_13) (n:=9) (by decide +kernel) block4300_13_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_13Unit : (win reps4 13 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 13 1 = [[12, 33, 66, 384]] by decide +kernel]
  exact head4300_13
theorem block4300_14_0_10 : part kit data 3 0 0 [17, 34, 72, 260] (win p43_14 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_14 : [[17, 34, 72, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_14) (n:=10) (by decide +kernel) block4300_14_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_14Unit : (win reps4 14 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 14 1 = [[17, 34, 72, 260]] by decide +kernel]
  exact head4300_14
theorem block4300_15_0_10 : part kit data 3 0 0 [17, 34, 72, 384] (win p43_15 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_15 : [[17, 34, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_15) (n:=10) (by decide +kernel) block4300_15_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_15Unit : (win reps4 15 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 15 1 = [[17, 34, 72, 384]] by decide +kernel]
  exact head4300_15

end EFL13M33Three.QuadNine.OddFour.Tables.Y7

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem block4300_16_0_10 : part kit data 3 0 0 [17, 34, 136, 260] (win p43_16 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_16 : [[17, 34, 136, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_16) (n:=10) (by decide +kernel) block4300_16_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_16Unit : (win reps4 16 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 16 1 = [[17, 34, 136, 260]] by decide +kernel]
  exact head4300_16
theorem block4300_17_0_10 : part kit data 3 0 0 [17, 36, 72, 384] (win p43_17 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_17 : [[17, 36, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_17) (n:=10) (by decide +kernel) block4300_17_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_17Unit : (win reps4 17 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 17 1 = [[17, 36, 72, 384]] by decide +kernel]
  exact head4300_17
theorem block4300_18_0_11 : part kit data 3 0 0 [20, 33, 66, 136] (win p43_18 0 11) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_18 : [[20, 33, 66, 136]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_18) (n:=11) (by decide +kernel) block4300_18_0_11) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_18Unit : (win reps4 18 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 18 1 = [[20, 33, 66, 136]] by decide +kernel]
  exact head4300_18
theorem block4300_19_0_10 : part kit data 3 0 0 [20, 33, 66, 384] (win p43_19 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_19 : [[20, 33, 66, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_19) (n:=10) (by decide +kernel) block4300_19_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_19Unit : (win reps4 19 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 19 1 = [[20, 33, 66, 384]] by decide +kernel]
  exact head4300_19
theorem block4300_20_0_10 : part kit data 3 0 0 [20, 33, 72, 130] (win p43_20 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_20 : [[20, 33, 72, 130]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_20) (n:=10) (by decide +kernel) block4300_20_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_20Unit : (win reps4 20 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 20 1 = [[20, 33, 72, 130]] by decide +kernel]
  exact head4300_20
theorem block4300_21_0_10 : part kit data 3 0 0 [20, 33, 72, 258] (win p43_21 0 10) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_21 : [[20, 33, 72, 258]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_21) (n:=10) (by decide +kernel) block4300_21_0_10) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_21Unit : (win reps4 21 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 21 1 = [[20, 33, 72, 258]] by decide +kernel]
  exact head4300_21
theorem block4300_22_0_9 : part kit data 3 0 0 [20, 33, 72, 384] (win p43_22 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_22 : [[20, 33, 72, 384]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_22) (n:=9) (by decide +kernel) block4300_22_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_22Unit : (win reps4 22 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 22 1 = [[20, 33, 72, 384]] by decide +kernel]
  exact head4300_22
theorem block4300_23_0_9 : part kit data 3 0 0 [33, 66, 136, 260] (win p43_23 0 9) 8543948143683640329580086824678208458410818089426611079788166431288878903122562200091848347746303 = true := 
  quick_part3 qset qplek qlen3 qlen0 qlen0 qtab3 qtab0 qtab0 (by decide +kernel)
theorem head4300_23 : [[33, 66, 136, 260]].all (rowCheck kit data bundle 4 3 0 0) = true :=
  finishPart (a:=4) (pack:=bundle) (endPart (gs:=p43_23) (n:=9) (by decide +kernel) block4300_23_0_9) (by decide +kernel) (quick_full qlen3 (by decide +kernel))
theorem head4300_23Unit : (win reps4 23 1).all (rowCheck kit data bundle 4 3 0 0) = true := by
  rw [show win reps4 23 1 = [[33, 66, 136, 260]] by decide +kernel]
  exact head4300_23

end EFL13M33Three.QuadNine.OddFour.Tables.Y7
