module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check4300_0_6 : (firstRows 4).all (rowCheck 4 3 0 0) = true := by decide +kernel

theorem book4300 : (firstRows 4).all (rowCheck 4 3 0 0) = true :=
  check4300_0_6

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
