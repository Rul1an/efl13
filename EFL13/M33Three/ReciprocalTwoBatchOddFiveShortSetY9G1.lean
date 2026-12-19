module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY9G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact0_0_64 : Memo.valid (kit.bits 0) 0 (win data0 0 64) = true := by decide +kernel
theorem fact0Length : data0.length = 64 := by decide +kernel
theorem fact0 : Memo.valid (kit.bits 0) 0 data0 = true :=
  endFact fact0Length fact0_0_64

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_57 : Memo.valid (kit.bits 1) 0 (win data1 0 57) = true := by decide +kernel
theorem fact1_57_64 : Memo.valid (kit.bits 1) 57 (win data1 57 7) = true := by decide +kernel
theorem fact1Length : data1.length = 64 := by decide +kernel
theorem fact1Join_0_64 : Memo.valid (kit.bits 1) 0 (win data1 0 64) = true :=
  splitFact (i:=0) (n:=57) (m:=7) fact1_0_57 fact1_57_64 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_64

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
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
theorem fact2_63_64 : Memo.valid (kit.bits 2) 63 (win data2 63 1) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2Length : data2.length = 64 := by decide +kernel
theorem fact2Join_0_18 : Memo.valid (kit.bits 2) 0 (win data2 0 18) = true :=
  splitFact (i:=0) (n:=9) (m:=9) fact2_0_9 fact2_9_18 (by rw [fact2Length]; decide)
theorem fact2Join_18_36 : Memo.valid (kit.bits 2) 18 (win data2 18 18) = true :=
  splitFact (i:=18) (n:=9) (m:=9) fact2_18_27 fact2_27_36 (by rw [fact2Length]; decide)
theorem fact2Join_0_36 : Memo.valid (kit.bits 2) 0 (win data2 0 36) = true :=
  splitFact (i:=0) (n:=18) (m:=18) fact2Join_0_18 fact2Join_18_36 (by rw [fact2Length]; decide)
theorem fact2Join_36_54 : Memo.valid (kit.bits 2) 36 (win data2 36 18) = true :=
  splitFact (i:=36) (n:=9) (m:=9) fact2_36_45 fact2_45_54 (by rw [fact2Length]; decide)
theorem fact2Join_54_64 : Memo.valid (kit.bits 2) 54 (win data2 54 10) = true :=
  splitFact (i:=54) (n:=9) (m:=1) fact2_54_63 fact2_63_64 (by rw [fact2Length]; decide)
theorem fact2Join_36_64 : Memo.valid (kit.bits 2) 36 (win data2 36 28) = true :=
  splitFact (i:=36) (n:=18) (m:=10) fact2Join_36_54 fact2Join_54_64 (by rw [fact2Length]; decide)
theorem fact2Join_0_64 : Memo.valid (kit.bits 2) 0 (win data2 0 64) = true :=
  splitFact (i:=0) (n:=36) (m:=28) fact2Join_0_36 fact2Join_36_64 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_64

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_5 : Memo.valid (kit.bits 3) 0 (win data3 0 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_5_10 : Memo.valid (kit.bits 3) 5 (win data3 5 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_10_15 : Memo.valid (kit.bits 3) 10 (win data3 10 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_15_20 : Memo.valid (kit.bits 3) 15 (win data3 15 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_20_25 : Memo.valid (kit.bits 3) 20 (win data3 20 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_25_30 : Memo.valid (kit.bits 3) 25 (win data3 25 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_30_35 : Memo.valid (kit.bits 3) 30 (win data3 30 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_35_40 : Memo.valid (kit.bits 3) 35 (win data3 35 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_40_45 : Memo.valid (kit.bits 3) 40 (win data3 40 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_45_50 : Memo.valid (kit.bits 3) 45 (win data3 45 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_50_55 : Memo.valid (kit.bits 3) 50 (win data3 50 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_55_60 : Memo.valid (kit.bits 3) 55 (win data3 55 5) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_60_64 : Memo.valid (kit.bits 3) 60 (win data3 60 4) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 64 := by decide +kernel
theorem fact3Join_5_15 : Memo.valid (kit.bits 3) 5 (win data3 5 10) = true :=
  splitFact (i:=5) (n:=5) (m:=5) fact3_5_10 fact3_10_15 (by rw [fact3Length]; decide)
theorem fact3Join_0_15 : Memo.valid (kit.bits 3) 0 (win data3 0 15) = true :=
  splitFact (i:=0) (n:=5) (m:=10) fact3_0_5 fact3Join_5_15 (by rw [fact3Length]; decide)
theorem fact3Join_20_30 : Memo.valid (kit.bits 3) 20 (win data3 20 10) = true :=
  splitFact (i:=20) (n:=5) (m:=5) fact3_20_25 fact3_25_30 (by rw [fact3Length]; decide)
theorem fact3Join_15_30 : Memo.valid (kit.bits 3) 15 (win data3 15 15) = true :=
  splitFact (i:=15) (n:=5) (m:=10) fact3_15_20 fact3Join_20_30 (by rw [fact3Length]; decide)
theorem fact3Join_0_30 : Memo.valid (kit.bits 3) 0 (win data3 0 30) = true :=
  splitFact (i:=0) (n:=15) (m:=15) fact3Join_0_15 fact3Join_15_30 (by rw [fact3Length]; decide)
theorem fact3Join_35_45 : Memo.valid (kit.bits 3) 35 (win data3 35 10) = true :=
  splitFact (i:=35) (n:=5) (m:=5) fact3_35_40 fact3_40_45 (by rw [fact3Length]; decide)
theorem fact3Join_30_45 : Memo.valid (kit.bits 3) 30 (win data3 30 15) = true :=
  splitFact (i:=30) (n:=5) (m:=10) fact3_30_35 fact3Join_35_45 (by rw [fact3Length]; decide)
theorem fact3Join_45_55 : Memo.valid (kit.bits 3) 45 (win data3 45 10) = true :=
  splitFact (i:=45) (n:=5) (m:=5) fact3_45_50 fact3_50_55 (by rw [fact3Length]; decide)
theorem fact3Join_55_64 : Memo.valid (kit.bits 3) 55 (win data3 55 9) = true :=
  splitFact (i:=55) (n:=5) (m:=4) fact3_55_60 fact3_60_64 (by rw [fact3Length]; decide)
theorem fact3Join_45_64 : Memo.valid (kit.bits 3) 45 (win data3 45 19) = true :=
  splitFact (i:=45) (n:=10) (m:=9) fact3Join_45_55 fact3Join_55_64 (by rw [fact3Length]; decide)
theorem fact3Join_30_64 : Memo.valid (kit.bits 3) 30 (win data3 30 34) = true :=
  splitFact (i:=30) (n:=15) (m:=19) fact3Join_30_45 fact3Join_45_64 (by rw [fact3Length]; decide)
theorem fact3Join_0_64 : Memo.valid (kit.bits 3) 0 (win data3 0 64) = true :=
  splitFact (i:=0) (n:=30) (m:=34) fact3Join_0_30 fact3Join_30_64 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_64

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY9
