module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W10K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w10 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free10 : ready (base roots) (colour w10) 0 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w10) (u:=0)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many10 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W10
