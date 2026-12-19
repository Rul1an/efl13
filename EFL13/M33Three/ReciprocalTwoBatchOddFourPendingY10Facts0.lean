module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact0_0_343 : Memo.valid (kit.bits 0) 0 (win data0 0 343) = true := by decide +kernel
theorem fact0Length : data0.length = 343 := by decide +kernel
theorem fact0 : Memo.valid (kit.bits 0) 0 data0 = true :=
  endFact fact0Length fact0_0_343

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
