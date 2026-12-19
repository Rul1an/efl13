module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem fact1_0_46 : Memo.valid (bits 1) 0 ((data1.drop 0).take 46) = true := by decide +kernel

theorem fact1_46_93 : Memo.valid (bits 1) 46 ((data1.drop 46).take 47) = true := by decide +kernel

theorem fact1_93_96 : Memo.valid (bits 1) 93 ((data1.drop 93).take 3) = true := by decide +kernel

theorem fact1 : Memo.valid (bits 1) 0 data1 = true :=
  (Memo.valid_append fact1_0_46 (Memo.valid_append fact1_46_93 fact1_93_96))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
