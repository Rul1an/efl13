module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFastRows
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePendingY0Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def src4 : Layer := [[9, 18, 36, 192], [9, 18, 192, 260], [9, 20, 34, 192], [9, 20, 192, 258], [9, 34, 192, 260], [9, 36, 192, 258], [9, 48, 66, 132], [9, 48, 66, 260], [9, 48, 68, 130], [9, 48, 68, 258], [9, 48, 130, 260], [9, 48, 132, 258], [9, 48, 192, 258], [9, 48, 192, 260], [10, 17, 36, 192], [10, 17, 192, 260], [10, 20, 33, 192], [10, 20, 192, 257], [10, 33, 192, 260], [10, 36, 192, 257], [10, 48, 65, 132], [10, 48, 65, 260], [10, 48, 68, 129], [10, 48, 68, 257], [10, 48, 129, 260], [10, 48, 132, 257], [10, 48, 192, 257], [10, 48, 192, 260], [12, 17, 34, 192], [12, 17, 192, 258], [12, 18, 33, 192], [12, 18, 192, 257], [12, 33, 192, 258], [12, 34, 192, 257], [12, 48, 65, 130], [12, 48, 65, 258], [12, 48, 66, 129], [12, 48, 66, 257], [12, 48, 129, 258], [12, 48, 130, 257], [12, 48, 192, 257], [12, 48, 192, 258], [17, 34, 68, 264], [17, 34, 132, 264], [17, 34, 192, 260], [17, 34, 192, 264], [17, 36, 66, 264], [17, 36, 130, 264], [17, 36, 192, 258], [17, 36, 192, 264], [17, 66, 132, 264], [17, 68, 130, 264], [18, 33, 68, 264], [18, 33, 132, 264], [18, 33, 192, 260], [18, 33, 192, 264], [18, 36, 65, 264], [18, 36, 129, 264], [18, 36, 192, 257], [18, 36, 192, 264], [18, 65, 132, 264], [18, 68, 129, 264], [20, 33, 66, 264], [20, 33, 130, 264], [20, 33, 192, 258], [20, 33, 192, 264], [20, 34, 65, 264], [20, 34, 129, 264], [20, 34, 192, 257], [20, 34, 192, 264], [20, 65, 130, 264], [20, 66, 129, 264], [33, 66, 132, 264], [33, 68, 130, 264], [34, 65, 132, 264], [34, 68, 129, 264], [36, 65, 130, 264], [36, 66, 129, 264], [48, 65, 130, 260], [48, 65, 130, 264], [48, 65, 132, 258], [48, 65, 132, 264], [48, 66, 129, 260], [48, 66, 129, 264], [48, 66, 132, 257], [48, 66, 132, 264], [48, 68, 129, 258], [48, 68, 129, 264], [48, 68, 130, 257], [48, 68, 130, 264]]
theorem enum4 : fastRows roots 4 = src4 := by decide +kernel
theorem rows4 : rows roots 4 = src4 := (fastRowsEq roots 4).symm.trans enum4

theorem norm4_0_48 : jumps roots reps4 (win src4 0 48) (win codes4 0 48) = true := by decide +kernel
theorem norm4_48_90 : jumps roots reps4 (win src4 48 42) (win codes4 48 42) = true := by decide +kernel
theorem norm4Join_0_90 : jumps roots reps4 (win src4 0 90) (win codes4 0 90) = true :=
  splitNorm (i:=0) (n:=48) (m:=42) norm4_0_48 norm4_48_90
theorem norm4 : jumps roots reps4 (rows roots 4) codes4 = true := by
  rw [rows4]
  exact endNorm (n:=90) (by decide +kernel) (by decide +kernel) norm4Join_0_90

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
