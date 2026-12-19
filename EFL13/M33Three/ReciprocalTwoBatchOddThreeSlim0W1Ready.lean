module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim0W1K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w1 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free1 : ready (base roots) (colour w1) 1 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w1) (u:=1)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many1 lastp
theorem free2 : ready (base roots) (colour w2) 8 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w1) (u:=8)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many2 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X0.SlimRows.W1
