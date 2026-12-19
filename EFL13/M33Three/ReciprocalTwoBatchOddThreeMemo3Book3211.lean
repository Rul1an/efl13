module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3211_0_7 : (((firstRows 3).drop 0).take 7).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_7_12 : (((firstRows 3).drop 7).take 5).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem book3211 : (firstRows 3).all (rowCheck 3 2 1 1) = true :=
  (joinRows check3211_0_7 check3211_7_12)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
