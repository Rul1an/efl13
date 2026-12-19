module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeMemo1Rules
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

theorem check4210_0_20 : (((kit.heads 4).drop 0).take 20).all (rowCheck 4 2 1 0) = true := by decide +kernel

theorem check4210_20_21 : (((kit.heads 4).drop 20).take 1).all (rowCheck 4 2 1 0) = true := by decide +kernel

theorem book4210 : (kit.heads 4).all (rowCheck 4 2 1 0) = true :=
  (joinRows check4210_0_20 check4210_20_21)

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.Shared.Close
