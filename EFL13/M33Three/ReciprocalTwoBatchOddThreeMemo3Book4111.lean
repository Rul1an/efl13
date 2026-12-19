module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check4111_0_6 : (firstRows 4).all (rowCheck 4 1 1 1) = true := by decide +kernel

theorem book4111 : (firstRows 4).all (rowCheck 4 1 1 1) = true :=
  check4111_0_6

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
