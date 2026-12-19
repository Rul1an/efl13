module
import all Mathlib.Data.List.Sort
public import EFL13.M33Three.ReciprocalTwoBatchOddFastRows
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPendingY10Base
public import EFL13.M33Three.ReciprocalTwoBatchOddFourWindows
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour.Tables.Y10
open Finset LL NineRows OddThree.OrbitRows
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384

def src4 : Layer := [[5, 10, 48, 192], [5, 10, 80, 160], [5, 18, 40, 192], [5, 18, 72, 160], [5, 24, 34, 192], [5, 24, 66, 160], [5, 34, 80, 136], [5, 40, 80, 130], [5, 48, 66, 136], [5, 48, 72, 130], [6, 9, 48, 192], [6, 9, 80, 160], [6, 17, 40, 192], [6, 17, 72, 160], [6, 24, 33, 192], [6, 24, 65, 160], [6, 33, 80, 136], [6, 40, 80, 129], [6, 48, 65, 136], [6, 48, 72, 129], [9, 18, 36, 192], [9, 18, 68, 160], [9, 20, 34, 192], [9, 20, 66, 160], [9, 34, 80, 132], [9, 36, 80, 130], [9, 48, 66, 132], [9, 48, 68, 130], [10, 17, 36, 192], [10, 17, 68, 160], [10, 20, 33, 192], [10, 20, 65, 160], [10, 33, 80, 132], [10, 36, 80, 129], [10, 48, 65, 132], [10, 48, 68, 129], [17, 34, 68, 136], [17, 34, 72, 132], [17, 36, 66, 136], [17, 36, 72, 130], [17, 40, 66, 132], [17, 40, 68, 130], [18, 33, 68, 136], [18, 33, 72, 132], [18, 36, 65, 136], [18, 36, 72, 129], [18, 40, 65, 132], [18, 40, 68, 129], [20, 33, 66, 136], [20, 33, 72, 130], [20, 34, 65, 136], [20, 34, 72, 129], [20, 40, 65, 130], [20, 40, 66, 129], [24, 33, 66, 132], [24, 33, 68, 130], [24, 34, 65, 132], [24, 34, 68, 129], [24, 36, 65, 130], [24, 36, 66, 129]]
theorem enum4 : fastRows roots 4 = src4 := by decide +kernel
theorem rows4 : rows roots 4 = src4 := (fastRowsEq roots 4).symm.trans enum4

theorem norm4_0_48 : jumps roots reps4 (win src4 0 48) (win codes4 0 48) = true := by decide +kernel
theorem norm4_48_60 : jumps roots reps4 (win src4 48 12) (win codes4 48 12) = true := by decide +kernel
theorem norm4Join_0_60 : jumps roots reps4 (win src4 0 60) (win codes4 0 60) = true :=
  splitNorm (i:=0) (n:=48) (m:=12) norm4_0_48 norm4_48_60
theorem norm4 : jumps roots reps4 (rows roots 4) codes4 = true := by
  rw [rows4]
  exact endNorm (n:=60) (by decide +kernel) (by decide +kernel) norm4Join_0_60

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
