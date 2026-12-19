module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_44 : Memo.valid (kit.bits 1) 0 ((data1.drop 0).take 44) = true := by decide +kernel

theorem fact1_44_88 : Memo.valid (kit.bits 1) 44 ((data1.drop 44).take 44) = true := by decide +kernel

theorem fact1_88_126 : Memo.valid (kit.bits 1) 88 ((data1.drop 88).take 38) = true := by decide +kernel

theorem fact1 : Memo.valid (kit.bits 1) 0 data1 = true :=
  (Memo.valid_append fact1_0_44 (Memo.valid_append fact1_44_88 fact1_88_126))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
