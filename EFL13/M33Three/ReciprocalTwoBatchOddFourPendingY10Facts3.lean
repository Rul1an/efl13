module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts3Part000
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts3Part001
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Facts3Part002
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 343 := by decide +kernel
theorem fact3Join_0_8 : Memo.valid (kit.bits 3) 0 (win data3 0 8) = true :=
  splitFact (i:=0) (n:=4) (m:=4) fact3_0_4 fact3_4_8 (by rw [fact3Length]; decide)
theorem fact3Join_12_23 : Memo.valid (kit.bits 3) 12 (win data3 12 11) = true :=
  splitFact (i:=12) (n:=7) (m:=4) fact3_12_19 fact3_19_23 (by rw [fact3Length]; decide)
theorem fact3Join_8_23 : Memo.valid (kit.bits 3) 8 (win data3 8 15) = true :=
  splitFact (i:=8) (n:=4) (m:=11) fact3_8_12 fact3Join_12_23 (by rw [fact3Length]; decide)
theorem fact3Join_0_23 : Memo.valid (kit.bits 3) 0 (win data3 0 23) = true :=
  splitFact (i:=0) (n:=8) (m:=15) fact3Join_0_8 fact3Join_8_23 (by rw [fact3Length]; decide)
theorem fact3Join_28_44 : Memo.valid (kit.bits 3) 28 (win data3 28 16) = true :=
  splitFact (i:=28) (n:=12) (m:=4) fact3_28_40 fact3_40_44 (by rw [fact3Length]; decide)
theorem fact3Join_23_44 : Memo.valid (kit.bits 3) 23 (win data3 23 21) = true :=
  splitFact (i:=23) (n:=5) (m:=16) fact3_23_28 fact3Join_28_44 (by rw [fact3Length]; decide)
theorem fact3Join_49_57 : Memo.valid (kit.bits 3) 49 (win data3 49 8) = true :=
  splitFact (i:=49) (n:=4) (m:=4) fact3_49_53 fact3_53_57 (by rw [fact3Length]; decide)
theorem fact3Join_44_57 : Memo.valid (kit.bits 3) 44 (win data3 44 13) = true :=
  splitFact (i:=44) (n:=5) (m:=8) fact3_44_49 fact3Join_49_57 (by rw [fact3Length]; decide)
theorem fact3Join_23_57 : Memo.valid (kit.bits 3) 23 (win data3 23 34) = true :=
  splitFact (i:=23) (n:=21) (m:=13) fact3Join_23_44 fact3Join_44_57 (by rw [fact3Length]; decide)
theorem fact3Join_0_57 : Memo.valid (kit.bits 3) 0 (win data3 0 57) = true :=
  splitFact (i:=0) (n:=23) (m:=34) fact3Join_0_23 fact3Join_23_57 (by rw [fact3Length]; decide)
theorem fact3Join_62_72 : Memo.valid (kit.bits 3) 62 (win data3 62 10) = true :=
  splitFact (i:=62) (n:=4) (m:=6) fact3_62_66 fact3_66_72 (by rw [fact3Length]; decide)
theorem fact3Join_57_72 : Memo.valid (kit.bits 3) 57 (win data3 57 15) = true :=
  splitFact (i:=57) (n:=5) (m:=10) fact3_57_62 fact3Join_62_72 (by rw [fact3Length]; decide)
theorem fact3Join_78_99 : Memo.valid (kit.bits 3) 78 (win data3 78 21) = true :=
  splitFact (i:=78) (n:=5) (m:=16) fact3_78_83 fact3_83_99 (by rw [fact3Length]; decide)
theorem fact3Join_72_99 : Memo.valid (kit.bits 3) 72 (win data3 72 27) = true :=
  splitFact (i:=72) (n:=6) (m:=21) fact3_72_78 fact3Join_78_99 (by rw [fact3Length]; decide)
theorem fact3Join_57_99 : Memo.valid (kit.bits 3) 57 (win data3 57 42) = true :=
  splitFact (i:=57) (n:=15) (m:=27) fact3Join_57_72 fact3Join_72_99 (by rw [fact3Length]; decide)
theorem fact3Join_103_134 : Memo.valid (kit.bits 3) 103 (win data3 103 31) = true :=
  splitFact (i:=103) (n:=19) (m:=12) fact3_103_122 fact3_122_134 (by rw [fact3Length]; decide)
theorem fact3Join_99_134 : Memo.valid (kit.bits 3) 99 (win data3 99 35) = true :=
  splitFact (i:=99) (n:=4) (m:=31) fact3_99_103 fact3Join_103_134 (by rw [fact3Length]; decide)
theorem fact3Join_154_343 : Memo.valid (kit.bits 3) 154 (win data3 154 189) = true :=
  splitFact (i:=154) (n:=53) (m:=136) fact3_154_207 fact3_207_343 (by rw [fact3Length]; decide)
theorem fact3Join_134_343 : Memo.valid (kit.bits 3) 134 (win data3 134 209) = true :=
  splitFact (i:=134) (n:=20) (m:=189) fact3_134_154 fact3Join_154_343 (by rw [fact3Length]; decide)
theorem fact3Join_99_343 : Memo.valid (kit.bits 3) 99 (win data3 99 244) = true :=
  splitFact (i:=99) (n:=35) (m:=209) fact3Join_99_134 fact3Join_134_343 (by rw [fact3Length]; decide)
theorem fact3Join_57_343 : Memo.valid (kit.bits 3) 57 (win data3 57 286) = true :=
  splitFact (i:=57) (n:=42) (m:=244) fact3Join_57_99 fact3Join_99_343 (by rw [fact3Length]; decide)
theorem fact3Join_0_343 : Memo.valid (kit.bits 3) 0 (win data3 0 343) = true :=
  splitFact (i:=0) (n:=57) (m:=286) fact3Join_0_57 fact3Join_57_343 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_343

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
