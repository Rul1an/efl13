module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo2Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check2221_0_1 : (((kit.heads 2).drop 0).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_1_2 : (((kit.heads 2).drop 1).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_2_3 : (((kit.heads 2).drop 2).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_3_4 : (((kit.heads 2).drop 3).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_4_5 : (((kit.heads 2).drop 4).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_5_6 : (((kit.heads 2).drop 5).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_6_7 : (((kit.heads 2).drop 6).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_7_8 : (((kit.heads 2).drop 7).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_8_9 : (((kit.heads 2).drop 8).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_9_10 : (((kit.heads 2).drop 9).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_10_11 : (((kit.heads 2).drop 10).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_11_12 : (((kit.heads 2).drop 11).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_12_13 : (((kit.heads 2).drop 12).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_13_14 : (((kit.heads 2).drop 13).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_14_15 : (((kit.heads 2).drop 14).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem book2221 : (kit.heads 2).all (rowCheck 2 2 2 1) = true :=
  (joinRows (joinRows (joinRows check2221_0_1 (joinRows check2221_1_2 check2221_2_3)) (joinRows (joinRows check2221_3_4 check2221_4_5) (joinRows check2221_5_6 check2221_6_7))) (joinRows (joinRows (joinRows check2221_7_8 check2221_8_9) (joinRows check2221_9_10 check2221_10_11)) (joinRows (joinRows check2221_11_12 check2221_12_13) (joinRows check2221_13_14 check2221_14_15))))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X2.SlimRows.Shared.Close
