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

def src2 : Layer := [[9, 18], [9, 20], [9, 34], [9, 36], [9, 48], [9, 66], [9, 68], [9, 130], [9, 132], [9, 192], [9, 258], [9, 260], [10, 17], [10, 20], [10, 33], [10, 36], [10, 48], [10, 65], [10, 68], [10, 129], [10, 132], [10, 192], [10, 257], [10, 260], [12, 17], [12, 18], [12, 33], [12, 34], [12, 48], [12, 65], [12, 66], [12, 129], [12, 130], [12, 192], [12, 257], [12, 258], [17, 34], [17, 36], [17, 66], [17, 68], [17, 130], [17, 132], [17, 192], [17, 258], [17, 260], [17, 264], [18, 33], [18, 36], [18, 65], [18, 68], [18, 129], [18, 132], [18, 192], [18, 257], [18, 260], [18, 264], [20, 33], [20, 34], [20, 65], [20, 66], [20, 129], [20, 130], [20, 192], [20, 257], [20, 258], [20, 264], [33, 66], [33, 68], [33, 130], [33, 132], [33, 192], [33, 258], [33, 260], [33, 264], [34, 65], [34, 68], [34, 129], [34, 132], [34, 192], [34, 257], [34, 260], [34, 264], [36, 65], [36, 66], [36, 129], [36, 130], [36, 192], [36, 257], [36, 258], [36, 264], [48, 65], [48, 66], [48, 68], [48, 129], [48, 130], [48, 132], [48, 192], [48, 257], [48, 258], [48, 260], [48, 264], [65, 130], [65, 132], [65, 258], [65, 260], [65, 264], [66, 129], [66, 132], [66, 257], [66, 260], [66, 264], [68, 129], [68, 130], [68, 257], [68, 258], [68, 264], [129, 258], [129, 260], [129, 264], [130, 257], [130, 260], [130, 264], [132, 257], [132, 258], [132, 264], [192, 257], [192, 258], [192, 260], [192, 264]]
theorem enum2 : fastRows roots 2 = src2 := by decide +kernel
theorem rows2 : rows roots 2 = src2 := (fastRowsEq roots 2).symm.trans enum2

theorem norm2_0_48 : jumps roots reps2 (win src2 0 48) (win codes2 0 48) = true := by decide +kernel
theorem norm2_48_96 : jumps roots reps2 (win src2 48 48) (win codes2 48 48) = true := by decide +kernel
theorem norm2_96_129 : jumps roots reps2 (win src2 96 33) (win codes2 96 33) = true := by decide +kernel
theorem norm2Join_48_129 : jumps roots reps2 (win src2 48 81) (win codes2 48 81) = true :=
  splitNorm (i:=48) (n:=48) (m:=33) norm2_48_96 norm2_96_129
theorem norm2Join_0_129 : jumps roots reps2 (win src2 0 129) (win codes2 0 129) = true :=
  splitNorm (i:=0) (n:=48) (m:=81) norm2_0_48 norm2Join_48_129
theorem norm2 : jumps roots reps2 (rows roots 2) codes2 = true := by
  rw [rows2]
  exact endNorm (n:=129) (by decide +kernel) (by decide +kernel) norm2Join_0_129

end EFL13M33Three.QuadNine.OddFour.Tables.FiveY0
