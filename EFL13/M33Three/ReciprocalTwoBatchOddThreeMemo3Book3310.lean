module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3310_0_9 : (((firstRows 3).drop 0).take 9).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_9_12 : (((firstRows 3).drop 9).take 3).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem book3310 : (firstRows 3).all (rowCheck 3 3 1 0) = true :=
  (joinRows check3310_0_9 check3310_9_12)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
