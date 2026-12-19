module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts2Part000
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts2Part001
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact2Length : data2.length = 144 := by decide +kernel
theorem fact2Join_0_18 : Memo.valid (kit.bits 2) 0 (win data2 0 18) = true :=
  splitFact (i:=0) (n:=9) (m:=9) fact2_0_9 fact2_9_18 (by rw [fact2Length]; decide)
theorem fact2Join_18_36 : Memo.valid (kit.bits 2) 18 (win data2 18 18) = true :=
  splitFact (i:=18) (n:=9) (m:=9) fact2_18_27 fact2_27_36 (by rw [fact2Length]; decide)
theorem fact2Join_0_36 : Memo.valid (kit.bits 2) 0 (win data2 0 36) = true :=
  splitFact (i:=0) (n:=18) (m:=18) fact2Join_0_18 fact2Join_18_36 (by rw [fact2Length]; decide)
theorem fact2Join_36_54 : Memo.valid (kit.bits 2) 36 (win data2 36 18) = true :=
  splitFact (i:=36) (n:=9) (m:=9) fact2_36_45 fact2_45_54 (by rw [fact2Length]; decide)
theorem fact2Join_54_74 : Memo.valid (kit.bits 2) 54 (win data2 54 20) = true :=
  splitFact (i:=54) (n:=11) (m:=9) fact2_54_65 fact2_65_74 (by rw [fact2Length]; decide)
theorem fact2Join_36_74 : Memo.valid (kit.bits 2) 36 (win data2 36 38) = true :=
  splitFact (i:=36) (n:=18) (m:=20) fact2Join_36_54 fact2Join_54_74 (by rw [fact2Length]; decide)
theorem fact2Join_0_74 : Memo.valid (kit.bits 2) 0 (win data2 0 74) = true :=
  splitFact (i:=0) (n:=36) (m:=38) fact2Join_0_36 fact2Join_36_74 (by rw [fact2Length]; decide)
theorem fact2Join_74_94 : Memo.valid (kit.bits 2) 74 (win data2 74 20) = true :=
  splitFact (i:=74) (n:=9) (m:=11) fact2_74_83 fact2_83_94 (by rw [fact2Length]; decide)
theorem fact2Join_94_114 : Memo.valid (kit.bits 2) 94 (win data2 94 20) = true :=
  splitFact (i:=94) (n:=11) (m:=9) fact2_94_105 fact2_105_114 (by rw [fact2Length]; decide)
theorem fact2Join_74_114 : Memo.valid (kit.bits 2) 74 (win data2 74 40) = true :=
  splitFact (i:=74) (n:=20) (m:=20) fact2Join_74_94 fact2Join_94_114 (by rw [fact2Length]; decide)
theorem fact2Join_114_133 : Memo.valid (kit.bits 2) 114 (win data2 114 19) = true :=
  splitFact (i:=114) (n:=9) (m:=10) fact2_114_123 fact2_123_133 (by rw [fact2Length]; decide)
theorem fact2Join_133_144 : Memo.valid (kit.bits 2) 133 (win data2 133 11) = true :=
  splitFact (i:=133) (n:=9) (m:=2) fact2_133_142 fact2_142_144 (by rw [fact2Length]; decide)
theorem fact2Join_114_144 : Memo.valid (kit.bits 2) 114 (win data2 114 30) = true :=
  splitFact (i:=114) (n:=19) (m:=11) fact2Join_114_133 fact2Join_133_144 (by rw [fact2Length]; decide)
theorem fact2Join_74_144 : Memo.valid (kit.bits 2) 74 (win data2 74 70) = true :=
  splitFact (i:=74) (n:=40) (m:=30) fact2Join_74_114 fact2Join_114_144 (by rw [fact2Length]; decide)
theorem fact2Join_0_144 : Memo.valid (kit.bits 2) 0 (win data2 0 144) = true :=
  splitFact (i:=0) (n:=74) (m:=70) fact2Join_0_74 fact2Join_74_144 (by rw [fact2Length]; decide)
theorem fact2 : Memo.valid (kit.bits 2) 0 data2 = true :=
  endFact fact2Length fact2Join_0_144

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
