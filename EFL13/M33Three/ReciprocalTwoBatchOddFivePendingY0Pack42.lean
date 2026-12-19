module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p42_0 : List (List ℕ) := [[0, 59], [38, 121], [64, 98], [80, 114], [136, 25], [15, 0], [67, 7], [67, 98]]
def p42_1 : List (List ℕ) := [[1, 9], [79, 53], [120, 52], [78, 92], [123, 47], [46, 122]]
def pack42 : List (List (List ℕ)) := [p42_0, p42_1]
theorem length42 : pack42.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
