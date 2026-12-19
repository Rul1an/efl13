module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W12K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w12 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free12 : ready (base roots) (colour w12) 3 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w12) (u:=3)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many12 lastp
theorem free13 : ready (base roots) (colour w13) 5 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w12) (u:=5)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many13 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W12
