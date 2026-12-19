module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo3Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check2221_0_2 : (((firstRows 2).drop 0).take 2).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_2_3 : (((firstRows 2).drop 2).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_3_4 : (((firstRows 2).drop 3).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_4_5 : (((firstRows 2).drop 4).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_5_6 : (((firstRows 2).drop 5).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_6_8 : (((firstRows 2).drop 6).take 2).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem check2221_8_9 : (((firstRows 2).drop 8).take 1).all (rowCheck 2 2 2 1) = true := by decide +kernel

theorem book2221 : (firstRows 2).all (rowCheck 2 2 2 1) = true :=
  (joinRows (joinRows check2221_0_2 (joinRows check2221_2_3 check2221_3_4)) (joinRows (joinRows check2221_4_5 check2221_5_6) (joinRows check2221_6_8 check2221_8_9)))

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X3.Duo.Shared.Close
