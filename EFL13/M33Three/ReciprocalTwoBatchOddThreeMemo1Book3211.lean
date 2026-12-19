module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check3211_0_3 : (((kit.heads 3).drop 0).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_3_6 : (((kit.heads 3).drop 3).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_6_9 : (((kit.heads 3).drop 6).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_9_12 : (((kit.heads 3).drop 9).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_12_16 : (((kit.heads 3).drop 12).take 4).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_16_19 : (((kit.heads 3).drop 16).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_19_22 : (((kit.heads 3).drop 19).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_22_25 : (((kit.heads 3).drop 22).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_25_28 : (((kit.heads 3).drop 25).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_28_31 : (((kit.heads 3).drop 28).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_31_34 : (((kit.heads 3).drop 31).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_34_37 : (((kit.heads 3).drop 34).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_37_40 : (((kit.heads 3).drop 37).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_40_43 : (((kit.heads 3).drop 40).take 3).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem check3211_43_44 : (((kit.heads 3).drop 43).take 1).all (rowCheck 3 2 1 1) = true := by decide +kernel

theorem book3211 : (kit.heads 3).all (rowCheck 3 2 1 1) = true :=
  (joinRows (joinRows (joinRows check3211_0_3 (joinRows check3211_3_6 check3211_6_9)) (joinRows (joinRows check3211_9_12 check3211_12_16) (joinRows check3211_16_19 check3211_19_22))) (joinRows (joinRows (joinRows check3211_22_25 check3211_25_28) (joinRows check3211_28_31 check3211_31_34)) (joinRows (joinRows check3211_34_37 check3211_37_40) (joinRows check3211_40_43 check3211_43_44))))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
