module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check4210_0_11 : (kit.heads 4).all (rowCheck 4 2 1 0) = true := by decide +kernel

theorem book4210 : (kit.heads 4).all (rowCheck 4 2 1 0) = true :=
  check4210_0_11

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
