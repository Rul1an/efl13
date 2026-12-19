module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W0K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w0 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free0 : ready (base roots) (colour w0) 5 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w0) (u:=5)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many0 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W0
