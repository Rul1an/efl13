module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K301
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W2K310
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem lastp : SlimCells.Last w2 p edges :=
  SlimCells.gather
    K012.solved
    K021.solved
    K102.solved
    K130.solved
    K211.solved
    K220.solved
    K301.solved
    K310.solved
theorem free2 : ready (base roots) (colour w2) 6 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w2) (u:=6)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many2 lastp
theorem free3 : ready (base roots) (colour w3) 7 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=p) (w:=w2) (u:=7)
    (by decide +kernel) (by decide +kernel) basicp
    (by decide +kernel) (by decide +kernel) many3 lastp

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W2
