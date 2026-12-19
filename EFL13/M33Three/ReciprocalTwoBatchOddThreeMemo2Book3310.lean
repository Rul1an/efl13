module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3310_0_8 : (((kit.heads 3).drop 0).take 8).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_8_16 : (((kit.heads 3).drop 8).take 8).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_16_24 : (((kit.heads 3).drop 16).take 8).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_24_25 : (((kit.heads 3).drop 24).take 1).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem book3310 : (kit.heads 3).all (rowCheck 3 3 1 0) = true :=
  (joinRows (joinRows check3310_0_8 check3310_8_16) (joinRows check3310_16_24 check3310_24_25))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
