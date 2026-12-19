module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Norm2
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Norm3
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Norm4
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Proper
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Stable
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def kit : Slim.Kit roots where
  palette := palette
  backs := backs
  heads := heads
  lab := lab
  tr := tri
  pos := by decide +kernel
  properAll := properAll
  stableAll := stableAll
  norm a lo hi A v := by
    rcases (show a = 2 ∨ a = 3 ∨ a = 4 by omega) with rfl|rfl|rfl
    · exact normalized tri norm2 A v
    · exact normalized tri norm3 A v
    · exact normalized tri norm4 A v
theorem width : kit.size = 144 := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
