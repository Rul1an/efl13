module
public import EFL13.M33Three.ReciprocalQuickOdd
public import EFL13.M33Three.ReciprocalTwoBatchOddFiveShortSetY18G0
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact0_0_72 : Memo.valid (kit.bits 0) 0 (win data0 0 72) = true := by decide +kernel
theorem fact0Length : data0.length = 72 := by decide +kernel
theorem fact0 : Memo.valid (kit.bits 0) 0 data0 = true :=
  endFact fact0Length fact0_0_72

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_57 : Memo.valid (kit.bits 1) 0 (win data1 0 57) = true := by decide +kernel
theorem fact1_57_72 : Memo.valid (kit.bits 1) 57 (win data1 57 15) = true := by decide +kernel
theorem fact1Length : data1.length = 72 := by decide +kernel
theorem fact1Join_0_72 : Memo.valid (kit.bits 1) 0 (win data1 0 72) = true :=
  splitFact (i:=0) (n:=57) (m:=15) fact1_0_57 fact1_57_72 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_72

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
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
theorem fact2_50_60 : Memo.valid (kit.bits 2) 50 (win data2 50 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_60_70 : Memo.valid (kit.bits 2) 60 (win data2 60 10) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2_70_72 : Memo.valid (kit.bits 2) 70 (win data2 70 2) = true := 
  quick_valid qset qplek rows2 qrij2 (by decide +kernel)
theorem fact2Length : data2.length = 72 := by decide +kernel
theorem fact2Join_0_20 : Memo.valid (kit.bits 2) 0 (win data2 0 20) = true :=
  splitFact (i:=0) (n:=10) (m:=10) fact2_0_10 fact2_10_20 (by rw [fact2Length]; decide)
theorem fact2Join_20_40 : Memo.valid (kit.bits 2) 20 (win data2 20 20) = true :=
  splitFact (i:=20) (n:=10) (m:=10) fact2_20_30 fact2_30_40 (by rw [fact2Length]; decide)
theorem fact2Join_0_40 : Memo.valid (kit.bits 2) 0 (win data2 0 40) = true :=
  splitFact (i:=0) (n:=20) (m:=20) fact2Join_0_20 fact2Join_20_40 (by rw [fact2Length]; decide)
theorem fact2Join_40_60 : Memo.valid (kit.bits 2) 40 (win data2 40 20) = true :=
  splitFact (i:=40) (n:=10) (m:=10) fact2_40_50 fact2_50_60 (by rw [fact2Length]; decide)
theorem fact2Join_60_72 : Memo.valid (kit.bits 2) 60 (win data2 60 12) = true :=
  splitFact (i:=60) (n:=10) (m:=2) fact2_60_70 fact2_70_72 (by rw [fact2Length]; decide)
theorem fact2Join_40_72 : Memo.valid (kit.bits 2) 40 (win data2 40 32) = true :=
  splitFact (i:=40) (n:=20) (m:=12) fact2Join_40_60 fact2Join_60_72 (by rw [fact2Length]; decide)
theorem fact2Join_0_72 : Memo.valid (kit.bits 2) 0 (win data2 0 72) = true :=
  splitFact (i:=0) (n:=40) (m:=32) fact2Join_0_40 fact2Join_40_72 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_72

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_0_7 : Memo.valid (kit.bits 3) 0 (win data3 0 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_7_14 : Memo.valid (kit.bits 3) 7 (win data3 7 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_14_21 : Memo.valid (kit.bits 3) 14 (win data3 14 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_21_28 : Memo.valid (kit.bits 3) 21 (win data3 21 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_28_35 : Memo.valid (kit.bits 3) 28 (win data3 28 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_35_42 : Memo.valid (kit.bits 3) 35 (win data3 35 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_42_49 : Memo.valid (kit.bits 3) 42 (win data3 42 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_49_57 : Memo.valid (kit.bits 3) 49 (win data3 49 8) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3_57_64 : Memo.valid (kit.bits 3) 57 (win data3 57 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_64_71 : Memo.valid (kit.bits 3) 64 (win data3 64 7) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)
theorem fact3_71_72 : Memo.valid (kit.bits 3) 71 (win data3 71 1) = true := 
  quick_valid qset qplek rows3 qrij3 (by decide +kernel)

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 72 := by decide +kernel
theorem fact3Join_0_14 : Memo.valid (kit.bits 3) 0 (win data3 0 14) = true :=
  splitFact (i:=0) (n:=7) (m:=7) fact3_0_7 fact3_7_14 (by rw [fact3Length]; decide)
theorem fact3Join_21_35 : Memo.valid (kit.bits 3) 21 (win data3 21 14) = true :=
  splitFact (i:=21) (n:=7) (m:=7) fact3_21_28 fact3_28_35 (by rw [fact3Length]; decide)
theorem fact3Join_14_35 : Memo.valid (kit.bits 3) 14 (win data3 14 21) = true :=
  splitFact (i:=14) (n:=7) (m:=14) fact3_14_21 fact3Join_21_35 (by rw [fact3Length]; decide)
theorem fact3Join_0_35 : Memo.valid (kit.bits 3) 0 (win data3 0 35) = true :=
  splitFact (i:=0) (n:=14) (m:=21) fact3Join_0_14 fact3Join_14_35 (by rw [fact3Length]; decide)
theorem fact3Join_42_57 : Memo.valid (kit.bits 3) 42 (win data3 42 15) = true :=
  splitFact (i:=42) (n:=7) (m:=8) fact3_42_49 fact3_49_57 (by rw [fact3Length]; decide)
theorem fact3Join_35_57 : Memo.valid (kit.bits 3) 35 (win data3 35 22) = true :=
  splitFact (i:=35) (n:=7) (m:=15) fact3_35_42 fact3Join_42_57 (by rw [fact3Length]; decide)
theorem fact3Join_64_72 : Memo.valid (kit.bits 3) 64 (win data3 64 8) = true :=
  splitFact (i:=64) (n:=7) (m:=1) fact3_64_71 fact3_71_72 (by rw [fact3Length]; decide)
theorem fact3Join_57_72 : Memo.valid (kit.bits 3) 57 (win data3 57 15) = true :=
  splitFact (i:=57) (n:=7) (m:=8) fact3_57_64 fact3Join_64_72 (by rw [fact3Length]; decide)
theorem fact3Join_35_72 : Memo.valid (kit.bits 3) 35 (win data3 35 37) = true :=
  splitFact (i:=35) (n:=22) (m:=15) fact3Join_35_57 fact3Join_57_72 (by rw [fact3Length]; decide)
theorem fact3Join_0_72 : Memo.valid (kit.bits 3) 0 (win data3 0 72) = true :=
  splitFact (i:=0) (n:=35) (m:=37) fact3Join_0_35 fact3Join_35_72 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_72

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem allFacts : Facts kit data := facts kit fact0 fact1 fact2 fact3

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY18
