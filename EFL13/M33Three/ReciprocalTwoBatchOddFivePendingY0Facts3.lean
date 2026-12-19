module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts3Part000
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts3Part001
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts3Part002
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Facts3Part003
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact3Length : data3.length = 144 := by decide +kernel
theorem fact3Join_6_14 : Memo.valid (kit.bits 3) 6 (win data3 6 8) = true :=
  splitFact (i:=6) (n:=4) (m:=4) fact3_6_10 fact3_10_14 (by rw [fact3Length]; decide)
theorem fact3Join_0_14 : Memo.valid (kit.bits 3) 0 (win data3 0 14) = true :=
  splitFact (i:=0) (n:=6) (m:=8) fact3_0_6 fact3Join_6_14 (by rw [fact3Length]; decide)
theorem fact3Join_21_30 : Memo.valid (kit.bits 3) 21 (win data3 21 9) = true :=
  splitFact (i:=21) (n:=5) (m:=4) fact3_21_26 fact3_26_30 (by rw [fact3Length]; decide)
theorem fact3Join_14_30 : Memo.valid (kit.bits 3) 14 (win data3 14 16) = true :=
  splitFact (i:=14) (n:=7) (m:=9) fact3_14_21 fact3Join_21_30 (by rw [fact3Length]; decide)
theorem fact3Join_0_30 : Memo.valid (kit.bits 3) 0 (win data3 0 30) = true :=
  splitFact (i:=0) (n:=14) (m:=16) fact3Join_0_14 fact3Join_14_30 (by rw [fact3Length]; decide)
theorem fact3Join_34_45 : Memo.valid (kit.bits 3) 34 (win data3 34 11) = true :=
  splitFact (i:=34) (n:=5) (m:=6) fact3_34_39 fact3_39_45 (by rw [fact3Length]; decide)
theorem fact3Join_30_45 : Memo.valid (kit.bits 3) 30 (win data3 30 15) = true :=
  splitFact (i:=30) (n:=4) (m:=11) fact3_30_34 fact3Join_34_45 (by rw [fact3Length]; decide)
theorem fact3Join_45_55 : Memo.valid (kit.bits 3) 45 (win data3 45 10) = true :=
  splitFact (i:=45) (n:=4) (m:=6) fact3_45_49 fact3_49_55 (by rw [fact3Length]; decide)
theorem fact3Join_55_67 : Memo.valid (kit.bits 3) 55 (win data3 55 12) = true :=
  splitFact (i:=55) (n:=4) (m:=8) fact3_55_59 fact3_59_67 (by rw [fact3Length]; decide)
theorem fact3Join_45_67 : Memo.valid (kit.bits 3) 45 (win data3 45 22) = true :=
  splitFact (i:=45) (n:=10) (m:=12) fact3Join_45_55 fact3Join_55_67 (by rw [fact3Length]; decide)
theorem fact3Join_30_67 : Memo.valid (kit.bits 3) 30 (win data3 30 37) = true :=
  splitFact (i:=30) (n:=15) (m:=22) fact3Join_30_45 fact3Join_45_67 (by rw [fact3Length]; decide)
theorem fact3Join_0_67 : Memo.valid (kit.bits 3) 0 (win data3 0 67) = true :=
  splitFact (i:=0) (n:=30) (m:=37) fact3Join_0_30 fact3Join_30_67 (by rw [fact3Length]; decide)
theorem fact3Join_71_81 : Memo.valid (kit.bits 3) 71 (win data3 71 10) = true :=
  splitFact (i:=71) (n:=6) (m:=4) fact3_71_77 fact3_77_81 (by rw [fact3Length]; decide)
theorem fact3Join_67_81 : Memo.valid (kit.bits 3) 67 (win data3 67 14) = true :=
  splitFact (i:=67) (n:=4) (m:=10) fact3_67_71 fact3Join_71_81 (by rw [fact3Length]; decide)
theorem fact3Join_81_95 : Memo.valid (kit.bits 3) 81 (win data3 81 14) = true :=
  splitFact (i:=81) (n:=10) (m:=4) fact3_81_91 fact3_91_95 (by rw [fact3Length]; decide)
theorem fact3Join_95_107 : Memo.valid (kit.bits 3) 95 (win data3 95 12) = true :=
  splitFact (i:=95) (n:=4) (m:=8) fact3_95_99 fact3_99_107 (by rw [fact3Length]; decide)
theorem fact3Join_81_107 : Memo.valid (kit.bits 3) 81 (win data3 81 26) = true :=
  splitFact (i:=81) (n:=14) (m:=12) fact3Join_81_95 fact3Join_95_107 (by rw [fact3Length]; decide)
theorem fact3Join_67_107 : Memo.valid (kit.bits 3) 67 (win data3 67 40) = true :=
  splitFact (i:=67) (n:=14) (m:=26) fact3Join_67_81 fact3Join_81_107 (by rw [fact3Length]; decide)
theorem fact3Join_112_121 : Memo.valid (kit.bits 3) 112 (win data3 112 9) = true :=
  splitFact (i:=112) (n:=4) (m:=5) fact3_112_116 fact3_116_121 (by rw [fact3Length]; decide)
theorem fact3Join_107_121 : Memo.valid (kit.bits 3) 107 (win data3 107 14) = true :=
  splitFact (i:=107) (n:=5) (m:=9) fact3_107_112 fact3Join_112_121 (by rw [fact3Length]; decide)
theorem fact3Join_121_135 : Memo.valid (kit.bits 3) 121 (win data3 121 14) = true :=
  splitFact (i:=121) (n:=10) (m:=4) fact3_121_131 fact3_131_135 (by rw [fact3Length]; decide)
theorem fact3Join_135_144 : Memo.valid (kit.bits 3) 135 (win data3 135 9) = true :=
  splitFact (i:=135) (n:=6) (m:=3) fact3_135_141 fact3_141_144 (by rw [fact3Length]; decide)
theorem fact3Join_121_144 : Memo.valid (kit.bits 3) 121 (win data3 121 23) = true :=
  splitFact (i:=121) (n:=14) (m:=9) fact3Join_121_135 fact3Join_135_144 (by rw [fact3Length]; decide)
theorem fact3Join_107_144 : Memo.valid (kit.bits 3) 107 (win data3 107 37) = true :=
  splitFact (i:=107) (n:=14) (m:=23) fact3Join_107_121 fact3Join_121_144 (by rw [fact3Length]; decide)
theorem fact3Join_67_144 : Memo.valid (kit.bits 3) 67 (win data3 67 77) = true :=
  splitFact (i:=67) (n:=40) (m:=37) fact3Join_67_107 fact3Join_107_144 (by rw [fact3Length]; decide)
theorem fact3Join_0_144 : Memo.valid (kit.bits 3) 0 (win data3 0 144) = true :=
  splitFact (i:=0) (n:=67) (m:=77) fact3Join_0_67 fact3Join_67_144 (by rw [fact3Length]; decide)
theorem fact3 : Memo.valid (kit.bits 3) 0 data3 = true :=
  endFact fact3Length fact3Join_0_144

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
