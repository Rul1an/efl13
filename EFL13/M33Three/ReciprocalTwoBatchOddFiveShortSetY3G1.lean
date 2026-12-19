module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY3G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact0_0_108 : Memo.valid (kit.bits 0) 0 (win data0 0 108) = true := by decide +kernel
theorem fact0Length : data0.length = 108 := by decide +kernel
theorem fact0 : Memo.valid (kit.bits 0) 0 data0 = true :=
  endFact fact0Length fact0_0_108

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_57 : Memo.valid (kit.bits 1) 0 (win data1 0 57) = true := by decide +kernel
theorem fact1_57_108 : Memo.valid (kit.bits 1) 57 (win data1 57 51) = true := by decide +kernel
theorem fact1Length : data1.length = 108 := by decide +kernel
theorem fact1Join_0_108 : Memo.valid (kit.bits 1) 0 (win data1 0 108) = true :=
  splitFact (i:=0) (n:=57) (m:=51) fact1_0_57 fact1_57_108 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_108

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_0_9 : Memo.valid (kit.bits 2) 0 (win data2 0 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_9_18 : Memo.valid (kit.bits 2) 9 (win data2 9 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_18_27 : Memo.valid (kit.bits 2) 18 (win data2 18 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_27_36 : Memo.valid (kit.bits 2) 27 (win data2 27 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_36_45 : Memo.valid (kit.bits 2) 36 (win data2 36 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_45_54 : Memo.valid (kit.bits 2) 45 (win data2 45 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_54_63 : Memo.valid (kit.bits 2) 54 (win data2 54 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_63_72 : Memo.valid (kit.bits 2) 63 (win data2 63 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2_72_81 : Memo.valid (kit.bits 2) 72 (win data2 72 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_81_90 : Memo.valid (kit.bits 2) 81 (win data2 81 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_90_99 : Memo.valid (kit.bits 2) 90 (win data2 90 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_99_108 : Memo.valid (kit.bits 2) 99 (win data2 99 9) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 108 := by decide +kernel
theorem fact2Join_9_27 : Memo.valid (kit.bits 2) 9 (win data2 9 18) = true :=
  splitFact (i:=9) (n:=9) (m:=9) fact2_9_18 fact2_18_27 (by rw [fact2Length]; decide)
theorem fact2Join_0_27 : Memo.valid (kit.bits 2) 0 (win data2 0 27) = true :=
  splitFact (i:=0) (n:=9) (m:=18) fact2_0_9 fact2Join_9_27 (by rw [fact2Length]; decide)
theorem fact2Join_36_54 : Memo.valid (kit.bits 2) 36 (win data2 36 18) = true :=
  splitFact (i:=36) (n:=9) (m:=9) fact2_36_45 fact2_45_54 (by rw [fact2Length]; decide)
theorem fact2Join_27_54 : Memo.valid (kit.bits 2) 27 (win data2 27 27) = true :=
  splitFact (i:=27) (n:=9) (m:=18) fact2_27_36 fact2Join_36_54 (by rw [fact2Length]; decide)
theorem fact2Join_0_54 : Memo.valid (kit.bits 2) 0 (win data2 0 54) = true :=
  splitFact (i:=0) (n:=27) (m:=27) fact2Join_0_27 fact2Join_27_54 (by rw [fact2Length]; decide)
theorem fact2Join_63_81 : Memo.valid (kit.bits 2) 63 (win data2 63 18) = true :=
  splitFact (i:=63) (n:=9) (m:=9) fact2_63_72 fact2_72_81 (by rw [fact2Length]; decide)
theorem fact2Join_54_81 : Memo.valid (kit.bits 2) 54 (win data2 54 27) = true :=
  splitFact (i:=54) (n:=9) (m:=18) fact2_54_63 fact2Join_63_81 (by rw [fact2Length]; decide)
theorem fact2Join_90_108 : Memo.valid (kit.bits 2) 90 (win data2 90 18) = true :=
  splitFact (i:=90) (n:=9) (m:=9) fact2_90_99 fact2_99_108 (by rw [fact2Length]; decide)
theorem fact2Join_81_108 : Memo.valid (kit.bits 2) 81 (win data2 81 27) = true :=
  splitFact (i:=81) (n:=9) (m:=18) fact2_81_90 fact2Join_90_108 (by rw [fact2Length]; decide)
theorem fact2Join_54_108 : Memo.valid (kit.bits 2) 54 (win data2 54 54) = true :=
  splitFact (i:=54) (n:=27) (m:=27) fact2Join_54_81 fact2Join_81_108 (by rw [fact2Length]; decide)
theorem fact2Join_0_108 : Memo.valid (kit.bits 2) 0 (win data2 0 108) = true :=
  splitFact (i:=0) (n:=54) (m:=54) fact2Join_0_54 fact2Join_54_108 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_108

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_4 : Memo.valid (kit.bits 3) 0 (win data3 0 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_4_8 : Memo.valid (kit.bits 3) 4 (win data3 4 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_8_12 : Memo.valid (kit.bits 3) 8 (win data3 8 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_12_16 : Memo.valid (kit.bits 3) 12 (win data3 12 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_16_20 : Memo.valid (kit.bits 3) 16 (win data3 16 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_20_24 : Memo.valid (kit.bits 3) 20 (win data3 20 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_24_28 : Memo.valid (kit.bits 3) 24 (win data3 24 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_28_32 : Memo.valid (kit.bits 3) 28 (win data3 28 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY3
