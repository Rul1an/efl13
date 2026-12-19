module
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K012
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K021
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K102
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K130
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K211
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K220
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K301A
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K301B
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K310A
public import EFL13.M33Three.ReciprocalTwoBatchOddThreeSlim1W15K310B
@[expose] public section

namespace EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15
open Finset LL NineRows
open OddTwo.Small (colour)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
theorem subpA : p.toFinset ⊆ pA.toFinset := by decide +kernel
theorem lastpA : SlimCells.Last w15 pA edges :=
  SlimCells.gather
    (SlimCells.extend subpA K012.solved)
    (SlimCells.extend subpA K021.solved)
    (SlimCells.extend subpA K102.solved)
    (SlimCells.extend subpA K130.solved)
    (SlimCells.extend subpA K211.solved)
    (SlimCells.extend subpA K220.solved)
    K301A.solved
    K310A.solved
theorem free15 : ready (base roots) (colour w15) 3 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=pA) (w:=w15) (u:=3)
    (by decide +kernel) (by decide +kernel) basicpA
    (by decide +kernel) (by decide +kernel) many15 lastpA
theorem free16 : ready (base roots) (colour w16) 6 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=pA) (w:=w15) (u:=6)
    (by decide +kernel) (by decide +kernel) basicpA
    (by decide +kernel) (by decide +kernel) many16 lastpA
theorem subpB : p.toFinset ⊆ pB.toFinset := by decide +kernel
theorem lastpB : SlimCells.Last w15 pB edges :=
  SlimCells.gather
    (SlimCells.extend subpB K012.solved)
    (SlimCells.extend subpB K021.solved)
    (SlimCells.extend subpB K102.solved)
    (SlimCells.extend subpB K130.solved)
    (SlimCells.extend subpB K211.solved)
    (SlimCells.extend subpB K220.solved)
    K301B.solved
    K310B.solved
theorem free17 : ready (base roots) (colour w17) 8 :=
  SlimCells.finish kit.lab kit.tr (E:=edges) (p:=pB) (w:=w15) (u:=8)
    (by decide +kernel) (by decide +kernel) basicpB
    (by decide +kernel) (by decide +kernel) many17 lastpB

end EFL13M33Three.QuadNine.OddThree.OrbitRows.X1.SlimRows.W15
