module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p41_0 : List (List ℕ) := [[0, 6, 1, 2], [5, 3, 2, 0], [5, 7, 3, 2], [0, 5, 7]]
def p41_1 : List (List ℕ) := [[5, 21, 62, 56, 8, 80], [19, 25, 5, 29, 8], [25, 43, 80, 104, 62, 29], [19, 56, 29, 121, 21], [5, 19, 25, 200, 21]]
def pack41 : List (List (List ℕ)) := [p41_0, p41_1]
theorem length41 : pack41.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
