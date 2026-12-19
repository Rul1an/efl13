module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3310_0_6 : (((kit.heads 3).drop 0).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_6_12 : (((kit.heads 3).drop 6).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_12_19 : (((kit.heads 3).drop 12).take 7).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_19_25 : (((kit.heads 3).drop 19).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_25_31 : (((kit.heads 3).drop 25).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_31_37 : (((kit.heads 3).drop 31).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_37_43 : (((kit.heads 3).drop 37).take 6).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem check3310_43_44 : (((kit.heads 3).drop 43).take 1).all (rowCheck 3 3 1 0) = true := by decide +kernel

theorem book3310 : (kit.heads 3).all (rowCheck 3 3 1 0) = true :=
  (joinRows (joinRows (joinRows check3310_0_6 check3310_6_12) (joinRows check3310_12_19 check3310_19_25)) (joinRows (joinRows check3310_25_31 check3310_31_37) (joinRows check3310_37_43 check3310_43_44)))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
