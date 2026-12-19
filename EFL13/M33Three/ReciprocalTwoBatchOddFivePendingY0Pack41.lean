module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p41_0 : List (List ℕ) := [[0, 7, 25, 38], [114, 80, 25], [13, 96, 111], [13, 25, 96]]
def p41_1 : List (List ℕ) := [[0, 1, 2], [3, 8, 55], [3, 78, 129]]
def pack41 : List (List (List ℕ)) := [p41_0, p41_1]
theorem length41 : pack41.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
