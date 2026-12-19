module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_83_89 : Memo.valid (kit.bits 3) 83 (win data3 83 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_89_95 : Memo.valid (kit.bits 3) 89 (win data3 89 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_95_101 : Memo.valid (kit.bits 3) 95 (win data3 95 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_101_108 : Memo.valid (kit.bits 3) 101 (win data3 101 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_108_115 : Memo.valid (kit.bits 3) 108 (win data3 108 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_115_120 : Memo.valid (kit.bits 3) 115 (win data3 115 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 120 := by decide +kernel
theorem fact3Join_6_18 : Memo.valid (kit.bits 3) 6 (win data3 6 12) = true :=
  splitFact (i:=6) (n:=6) (m:=6) fact3_6_12 fact3_12_18 (by rw [fact3Length]; decide)
theorem fact3Join_0_18 : Memo.valid (kit.bits 3) 0 (win data3 0 18) = true :=
  splitFact (i:=0) (n:=6) (m:=12) fact3_0_6 fact3Join_6_18 (by rw [fact3Length]; decide)
theorem fact3Join_18_53 : Memo.valid (kit.bits 3) 18 (win data3 18 35) = true :=
  splitFact (i:=18) (n:=8) (m:=27) fact3_18_26 fact3_26_53 (by rw [fact3Length]; decide)
theorem fact3Join_53_76 : Memo.valid (kit.bits 3) 53 (win data3 53 23) = true :=
  splitFact (i:=53) (n:=13) (m:=10) fact3_53_66 fact3_66_76 (by rw [fact3Length]; decide)
theorem fact3Join_18_76 : Memo.valid (kit.bits 3) 18 (win data3 18 58) = true :=
  splitFact (i:=18) (n:=35) (m:=23) fact3Join_18_53 fact3Join_53_76 (by rw [fact3Length]; decide)
theorem fact3Join_0_76 : Memo.valid (kit.bits 3) 0 (win data3 0 76) = true :=
  splitFact (i:=0) (n:=18) (m:=58) fact3Join_0_18 fact3Join_18_76 (by rw [fact3Length]; decide)
theorem fact3Join_83_95 : Memo.valid (kit.bits 3) 83 (win data3 83 12) = true :=
  splitFact (i:=83) (n:=6) (m:=6) fact3_83_89 fact3_89_95 (by rw [fact3Length]; decide)
theorem fact3Join_76_95 : Memo.valid (kit.bits 3) 76 (win data3 76 19) = true :=
  splitFact (i:=76) (n:=7) (m:=12) fact3_76_83 fact3Join_83_95 (by rw [fact3Length]; decide)
theorem fact3Join_95_108 : Memo.valid (kit.bits 3) 95 (win data3 95 13) = true :=
  splitFact (i:=95) (n:=6) (m:=7) fact3_95_101 fact3_101_108 (by rw [fact3Length]; decide)
theorem fact3Join_108_120 : Memo.valid (kit.bits 3) 108 (win data3 108 12) = true :=
  splitFact (i:=108) (n:=7) (m:=5) fact3_108_115 fact3_115_120 (by rw [fact3Length]; decide)
theorem fact3Join_95_120 : Memo.valid (kit.bits 3) 95 (win data3 95 25) = true :=
  splitFact (i:=95) (n:=13) (m:=12) fact3Join_95_108 fact3Join_108_120 (by rw [fact3Length]; decide)
theorem fact3Join_76_120 : Memo.valid (kit.bits 3) 76 (win data3 76 44) = true :=
  splitFact (i:=76) (n:=19) (m:=25) fact3Join_76_95 fact3Join_95_120 (by rw [fact3Length]; decide)
theorem fact3Join_0_120 : Memo.valid (kit.bits 3) 0 (win data3 0 120) = true :=
  splitFact (i:=0) (n:=76) (m:=44) fact3Join_0_76 fact3Join_76_120 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_120

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
