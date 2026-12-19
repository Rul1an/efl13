module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p43_0 : List (List ℕ) := [[0], [2], [61], [63], [7], [5], [58], [56]]
def p43_1 : List (List ℕ) := [[5], [21], [68], [146], [121], [25], [8], [135], [207]]
def pack43 : List (List (List ℕ)) := [p43_0, p43_1]
theorem length43 : pack43.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
