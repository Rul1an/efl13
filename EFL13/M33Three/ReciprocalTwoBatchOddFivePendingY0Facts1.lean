module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Data
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_57 : Memo.valid (kit.bits 1) 0 (win data1 0 57) = true := by decide +kernel
theorem fact1_57_119 : Memo.valid (kit.bits 1) 57 (win data1 57 62) = true := by decide +kernel
theorem fact1_119_144 : Memo.valid (kit.bits 1) 119 (win data1 119 25) = true := by decide +kernel
theorem fact1Length : data1.length = 144 := by decide +kernel
theorem fact1Join_57_144 : Memo.valid (kit.bits 1) 57 (win data1 57 87) = true :=
  splitFact (i:=57) (n:=62) (m:=25) fact1_57_119 fact1_119_144 (by rw [fact1Length]; decide)
theorem fact1Join_0_144 : Memo.valid (kit.bits 1) 0 (win data1 0 144) = true :=
  splitFact (i:=0) (n:=57) (m:=87) fact1_0_57 fact1Join_57_144 (by rw [fact1Length]; decide)
theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  endFact fact1Length fact1Join_0_144

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
