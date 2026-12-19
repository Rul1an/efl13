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

def src2 : Layer := [[5, 10], [5, 18], [5, 24], [5, 34], [5, 40], [5, 48], [5, 66], [5, 72], [5, 80], [5, 130], [5, 136], [5, 160], [5, 192], [6, 9], [6, 17], [6, 24], [6, 33], [6, 40], [6, 48], [6, 65], [6, 72], [6, 80], [6, 129], [6, 136], [6, 160], [6, 192], [9, 18], [9, 20], [9, 34], [9, 36], [9, 48], [9, 66], [9, 68], [9, 80], [9, 130], [9, 132], [9, 160], [9, 192], [10, 17], [10, 20], [10, 33], [10, 36], [10, 48], [10, 65], [10, 68], [10, 80], [10, 129], [10, 132], [10, 160], [10, 192], [17, 34], [17, 36], [17, 40], [17, 66], [17, 68], [17, 72], [17, 130], [17, 132], [17, 136], [17, 160], [17, 192], [18, 33], [18, 36], [18, 40], [18, 65], [18, 68], [18, 72], [18, 129], [18, 132], [18, 136], [18, 160], [18, 192], [20, 33], [20, 34], [20, 40], [20, 65], [20, 66], [20, 72], [20, 129], [20, 130], [20, 136], [20, 160], [20, 192], [24, 33], [24, 34], [24, 36], [24, 65], [24, 66], [24, 68], [24, 129], [24, 130], [24, 132], [24, 160], [24, 192], [33, 66], [33, 68], [33, 72], [33, 80], [33, 130], [33, 132], [33, 136], [33, 192], [34, 65], [34, 68], [34, 72], [34, 80], [34, 129], [34, 132], [34, 136], [34, 192], [36, 65], [36, 66], [36, 72], [36, 80], [36, 129], [36, 130], [36, 136], [36, 192], [40, 65], [40, 66], [40, 68], [40, 80], [40, 129], [40, 130], [40, 132], [40, 192], [48, 65], [48, 66], [48, 68], [48, 72], [48, 129], [48, 130], [48, 132], [48, 136], [48, 192], [65, 130], [65, 132], [65, 136], [65, 160], [66, 129], [66, 132], [66, 136], [66, 160], [68, 129], [68, 130], [68, 136], [68, 160], [72, 129], [72, 130], [72, 132], [72, 160], [80, 129], [80, 130], [80, 132], [80, 136], [80, 160]]
theorem enum2 : fastRows roots 2 = src2 := by decide +kernel
theorem rows2 : rows roots 2 = src2 := (fastRowsEq roots 2).symm.trans enum2

theorem norm2_0_48 : jumps roots reps2 (win src2 0 48) (win codes2 0 48) = true := by decide +kernel
theorem norm2_48_96 : jumps roots reps2 (win src2 48 48) (win codes2 48 48) = true := by decide +kernel
theorem norm2_96_144 : jumps roots reps2 (win src2 96 48) (win codes2 96 48) = true := by decide +kernel
theorem norm2_144_156 : jumps roots reps2 (win src2 144 12) (win codes2 144 12) = true := by decide +kernel
theorem norm2Join_0_96 : jumps roots reps2 (win src2 0 96) (win codes2 0 96) = true :=
  splitNorm (i:=0) (n:=48) (m:=48) norm2_0_48 norm2_48_96
theorem norm2Join_96_156 : jumps roots reps2 (win src2 96 60) (win codes2 96 60) = true :=
  splitNorm (i:=96) (n:=48) (m:=12) norm2_96_144 norm2_144_156
theorem norm2Join_0_156 : jumps roots reps2 (win src2 0 156) (win codes2 0 156) = true :=
  splitNorm (i:=0) (n:=96) (m:=60) norm2Join_0_96 norm2Join_96_156
theorem norm2 : jumps roots reps2 (rows roots 2) codes2 = true := by
  rw [rows2]
  exact endNorm (n:=156) (by decide +kernel) (by decide +kernel) norm2Join_0_156

end EFL13M33Three.QuadNine.OddFour.Tables.Y10
