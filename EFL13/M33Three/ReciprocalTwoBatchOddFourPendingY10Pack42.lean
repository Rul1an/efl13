module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p42_0 : List (List ℕ) := [[0, 6, 1], [57, 5, 2], [58, 3], [7, 59, 2], [4, 60], [61, 156], [100, 97], [6, 228, 7, 224], [63, 6], [0, 5], [0, 3]]
def p42_1 : List (List ℕ) := [[5, 80, 104], [68, 43, 62], [76, 8], [19, 67, 135], [29, 146], [121, 184], [56, 199], [29, 80], [5, 21, 29], [5, 50]]
def pack42 : List (List (List ℕ)) := [p42_0, p42_1]
theorem length42 : pack42.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
