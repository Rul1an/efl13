module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W5K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w5 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free5 : ready (base roots) (colour w5) 4 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w5) (u:=4)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many5 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W5
