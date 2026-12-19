module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo0Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3220_0_4 : (((kit.heads 3).drop 0).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_4_8 : (((kit.heads 3).drop 4).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_8_12 : (((kit.heads 3).drop 8).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_12_16 : (((kit.heads 3).drop 12).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_16_20 : (((kit.heads 3).drop 16).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_20_22 : (((kit.heads 3).drop 20).take 2).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem book3220 : (kit.heads 3).all (rowCheck 3 2 2 0) = true :=
  (joinRows (joinRows check3220_0_4 (joinRows check3220_4_8 check3220_8_12)) (joinRows check3220_12_16 (joinRows check3220_16_20 check3220_20_22)))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.Shared.Close
