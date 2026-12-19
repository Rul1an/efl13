module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo0Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3310_0_7 : (((kit.heads 3).drop 0).take 7).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_7_14 : (((kit.heads 3).drop 7).take 7).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_14_22 : (((kit.heads 3).drop 14).take 8).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem book3310 : (kit.heads 3).all (rowCheck 3 3 1 0) = true :=
  (joinRows check3310_0_7 (joinRows check3310_7_14 check3310_14_22))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
