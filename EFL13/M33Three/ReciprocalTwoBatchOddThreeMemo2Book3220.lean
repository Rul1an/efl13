module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3220_0_4 : (((kit.heads 3).drop 0).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_4_8 : (((kit.heads 3).drop 4).take 4).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_8_13 : (((kit.heads 3).drop 8).take 5).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_13_18 : (((kit.heads 3).drop 13).take 5).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_18_23 : (((kit.heads 3).drop 18).take 5).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem check3220_23_25 : (((kit.heads 3).drop 23).take 2).all (rowCheck 3 2 2 0) = true := by decide +kernel

theorem book3220 : (kit.heads 3).all (rowCheck 3 2 2 0) = true :=
  (joinRows (joinRows check3220_0_4 (joinRows check3220_4_8 check3220_8_13)) (joinRows check3220_13_18 (joinRows check3220_18_23 check3220_23_25)))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
