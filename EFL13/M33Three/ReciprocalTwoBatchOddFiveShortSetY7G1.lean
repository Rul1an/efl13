module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY7G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact0_0_120 : Memo.valid (kit.bits 0) 0 (win data0 0 120) = true := by decide +kernel
theorem fact0Length : data0.length = 120 := by decide +kernel
theorem fact0 : Memo.valid (kit.bits 0) 0 data0 = true :=
  endFact fact0Length fact0_0_120

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_58 : Memo.valid (kit.bits 1) 0 (win data1 0 58) = true := by decide +kernel
theorem fact1_58_115 : Memo.valid (kit.bits 1) 58 (win data1 58 57) = true := by decide +kernel
theorem fact1_115_120 : Memo.valid (kit.bits 1) 115 (win data1 115 5) = true := by decide +kernel
theorem fact1Length : data1.length = 120 := by decide +kernel
theorem fact1Join_58_120 : Memo.valid (kit.bits 1) 58 (win data1 58 62) = true :=
  splitFact (i:=58) (n:=57) (m:=5) fact1_58_115 fact1_115_120 (by rw [fact1Length]; decide)
theorem fact1Join_0_120 : Memo.valid (kit.bits 1) 0 (win data1 0 120) = true :=
  splitFact (i:=0) (n:=58) (m:=62) fact1_0_58 fact1Join_58_120 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_120

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_0_10 : Memo.valid (kit.bits 2) 0 (win data2 0 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_10_20 : Memo.valid (kit.bits 2) 10 (win data2 10 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_20_30 : Memo.valid (kit.bits 2) 20 (win data2 20 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_30_40 : Memo.valid (kit.bits 2) 30 (win data2 30 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_40_50 : Memo.valid (kit.bits 2) 40 (win data2 40 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_50_61 : Memo.valid (kit.bits 2) 50 (win data2 50 11) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_61_71 : Memo.valid (kit.bits 2) 61 (win data2 61 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_71_81 : Memo.valid (kit.bits 2) 71 (win data2 71 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_81_91 : Memo.valid (kit.bits 2) 81 (win data2 81 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_91_101 : Memo.valid (kit.bits 2) 91 (win data2 91 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_101_111 : Memo.valid (kit.bits 2) 101 (win data2 101 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_111_120 : Memo.valid (kit.bits 2) 111 (win data2 111 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 120 := by decide +kernel
theorem fact2Join_10_30 : Memo.valid (kit.bits 2) 10 (win data2 10 20) = true :=
  splitFact (i:=10) (n:=10) (m:=10) fact2_10_20 fact2_20_30 (by rw [fact2Length]; decide)
theorem fact2Join_0_30 : Memo.valid (kit.bits 2) 0 (win data2 0 30) = true :=
  splitFact (i:=0) (n:=10) (m:=20) fact2_0_10 fact2Join_10_30 (by rw [fact2Length]; decide)
theorem fact2Join_40_61 : Memo.valid (kit.bits 2) 40 (win data2 40 21) = true :=
  splitFact (i:=40) (n:=10) (m:=11) fact2_40_50 fact2_50_61 (by rw [fact2Length]; decide)
theorem fact2Join_30_61 : Memo.valid (kit.bits 2) 30 (win data2 30 31) = true :=
  splitFact (i:=30) (n:=10) (m:=21) fact2_30_40 fact2Join_40_61 (by rw [fact2Length]; decide)
theorem fact2Join_0_61 : Memo.valid (kit.bits 2) 0 (win data2 0 61) = true :=
  splitFact (i:=0) (n:=30) (m:=31) fact2Join_0_30 fact2Join_30_61 (by rw [fact2Length]; decide)
theorem fact2Join_71_91 : Memo.valid (kit.bits 2) 71 (win data2 71 20) = true :=
  splitFact (i:=71) (n:=10) (m:=10) fact2_71_81 fact2_81_91 (by rw [fact2Length]; decide)
theorem fact2Join_61_91 : Memo.valid (kit.bits 2) 61 (win data2 61 30) = true :=
  splitFact (i:=61) (n:=10) (m:=20) fact2_61_71 fact2Join_71_91 (by rw [fact2Length]; decide)
theorem fact2Join_101_120 : Memo.valid (kit.bits 2) 101 (win data2 101 19) = true :=
  splitFact (i:=101) (n:=10) (m:=9) fact2_101_111 fact2_111_120 (by rw [fact2Length]; decide)
theorem fact2Join_91_120 : Memo.valid (kit.bits 2) 91 (win data2 91 29) = true :=
  splitFact (i:=91) (n:=10) (m:=19) fact2_91_101 fact2Join_101_120 (by rw [fact2Length]; decide)
theorem fact2Join_61_120 : Memo.valid (kit.bits 2) 61 (win data2 61 59) = true :=
  splitFact (i:=61) (n:=30) (m:=29) fact2Join_61_91 fact2Join_91_120 (by rw [fact2Length]; decide)
theorem fact2Join_0_120 : Memo.valid (kit.bits 2) 0 (win data2 0 120) = true :=
  splitFact (i:=0) (n:=61) (m:=59) fact2Join_0_61 fact2Join_61_120 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_120

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_6 : Memo.valid (kit.bits 3) 0 (win data3 0 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_6_12 : Memo.valid (kit.bits 3) 6 (win data3 6 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_12_18 : Memo.valid (kit.bits 3) 12 (win data3 12 6) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_18_26 : Memo.valid (kit.bits 3) 18 (win data3 18 8) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_26_53 : Memo.valid (kit.bits 3) 26 (win data3 26 27) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_53_66 : Memo.valid (kit.bits 3) 53 (win data3 53 13) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_66_76 : Memo.valid (kit.bits 3) 66 (win data3 66 10) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_76_83 : Memo.valid (kit.bits 3) 76 (win data3 76 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY7
