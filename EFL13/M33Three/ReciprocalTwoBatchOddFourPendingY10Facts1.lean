module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_58 : Memo.valid (kit.bits 1) 0 (win data1 0 58) = true := by decide +kernel
theorem fact1_58_125 : Memo.valid (kit.bits 1) 58 (win data1 58 67) = true := by decide +kernel
theorem fact1_125_343 : Memo.valid (kit.bits 1) 125 (win data1 125 218) = true := by decide +kernel
theorem fact1Length : data1.length = 343 := by decide +kernel
theorem fact1Join_58_343 : Memo.valid (kit.bits 1) 58 (win data1 58 285) = true :=
  splitFact (i:=58) (n:=67) (m:=218) fact1_58_125 fact1_125_343 (by rw [fact1Length]; decide)
theorem fact1Join_0_343 : Memo.valid (kit.bits 1) 0 (win data1 0 343) = true :=
  splitFact (i:=0) (n:=58) (m:=285) fact1_0_58 fact1Join_58_343 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_343

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
