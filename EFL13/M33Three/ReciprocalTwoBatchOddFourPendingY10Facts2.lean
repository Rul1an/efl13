module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts2Part000
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts2Part001
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts2Part002
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 229 := by decide +kernel
theorem fact2Join_0_14 : Memo.valid (kit.bits 2) 0 (win data2 0 14) = true :=
  splitFact (i:=0) (n:=7) (m:=7) fact2_0_7 fact2_7_14 (by rw [fact2Length]; decide)
theorem fact2Join_21_43 : Memo.valid (kit.bits 2) 21 (win data2 21 22) = true :=
  splitFact (i:=21) (n:=7) (m:=15) fact2_21_28 fact2_28_43 (by rw [fact2Length]; decide)
theorem fact2Join_14_43 : Memo.valid (kit.bits 2) 14 (win data2 14 29) = true :=
  splitFact (i:=14) (n:=7) (m:=22) fact2_14_21 fact2Join_21_43 (by rw [fact2Length]; decide)
theorem fact2Join_0_43 : Memo.valid (kit.bits 2) 0 (win data2 0 43) = true :=
  splitFact (i:=0) (n:=14) (m:=29) fact2Join_0_14 fact2Join_14_43 (by rw [fact2Length]; decide)
theorem fact2Join_43_57 : Memo.valid (kit.bits 2) 43 (win data2 43 14) = true :=
  splitFact (i:=43) (n:=7) (m:=7) fact2_43_50 fact2_50_57 (by rw [fact2Length]; decide)
theorem fact2Join_64_79 : Memo.valid (kit.bits 2) 64 (win data2 64 15) = true :=
  splitFact (i:=64) (n:=8) (m:=7) fact2_64_72 fact2_72_79 (by rw [fact2Length]; decide)
theorem fact2Join_57_79 : Memo.valid (kit.bits 2) 57 (win data2 57 22) = true :=
  splitFact (i:=57) (n:=7) (m:=15) fact2_57_64 fact2Join_64_79 (by rw [fact2Length]; decide)
theorem fact2Join_43_79 : Memo.valid (kit.bits 2) 43 (win data2 43 36) = true :=
  splitFact (i:=43) (n:=14) (m:=22) fact2Join_43_57 fact2Join_57_79 (by rw [fact2Length]; decide)
theorem fact2Join_0_79 : Memo.valid (kit.bits 2) 0 (win data2 0 79) = true :=
  splitFact (i:=0) (n:=43) (m:=36) fact2Join_0_43 fact2Join_43_79 (by rw [fact2Length]; decide)
theorem fact2Join_79_101 : Memo.valid (kit.bits 2) 79 (win data2 79 22) = true :=
  splitFact (i:=79) (n:=7) (m:=15) fact2_79_86 fact2_86_101 (by rw [fact2Length]; decide)
theorem fact2Join_108_130 : Memo.valid (kit.bits 2) 108 (win data2 108 22) = true :=
  splitFact (i:=108) (n:=15) (m:=7) fact2_108_123 fact2_123_130 (by rw [fact2Length]; decide)
theorem fact2Join_101_130 : Memo.valid (kit.bits 2) 101 (win data2 101 29) = true :=
  splitFact (i:=101) (n:=7) (m:=22) fact2_101_108 fact2Join_108_130 (by rw [fact2Length]; decide)
theorem fact2Join_79_130 : Memo.valid (kit.bits 2) 79 (win data2 79 51) = true :=
  splitFact (i:=79) (n:=22) (m:=29) fact2Join_79_101 fact2Join_101_130 (by rw [fact2Length]; decide)
theorem fact2Join_130_145 : Memo.valid (kit.bits 2) 130 (win data2 130 15) = true :=
  splitFact (i:=130) (n:=8) (m:=7) fact2_130_138 fact2_138_145 (by rw [fact2Length]; decide)
theorem fact2Join_158_229 : Memo.valid (kit.bits 2) 158 (win data2 158 71) = true :=
  splitFact (i:=158) (n:=28) (m:=43) fact2_158_186 fact2_186_229 (by rw [fact2Length]; decide)
theorem fact2Join_145_229 : Memo.valid (kit.bits 2) 145 (win data2 145 84) = true :=
  splitFact (i:=145) (n:=13) (m:=71) fact2_145_158 fact2Join_158_229 (by rw [fact2Length]; decide)
theorem fact2Join_130_229 : Memo.valid (kit.bits 2) 130 (win data2 130 99) = true :=
  splitFact (i:=130) (n:=15) (m:=84) fact2Join_130_145 fact2Join_145_229 (by rw [fact2Length]; decide)
theorem fact2Join_79_229 : Memo.valid (kit.bits 2) 79 (win data2 79 150) = true :=
  splitFact (i:=79) (n:=51) (m:=99) fact2Join_79_130 fact2Join_130_229 (by rw [fact2Length]; decide)
theorem fact2Join_0_229 : Memo.valid (kit.bits 2) 0 (win data2 0 229) = true :=
  splitFact (i:=0) (n:=79) (m:=150) fact2Join_0_79 fact2Join_79_229 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_229

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
