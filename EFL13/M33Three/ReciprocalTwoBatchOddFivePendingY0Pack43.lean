module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def p43_0 : List (List ℕ) := [[38], [80], [0], [121], [64], [136], [96], [13]]
def p43_1 : List (List ℕ) := [[1], [54], [130], [97], [79], [8], [94], [123]]
def pack43 : List (List (List ℕ)) := [p43_0, p43_1]
theorem length43 : pack43.length = reps4.length := by decide +kernel

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
