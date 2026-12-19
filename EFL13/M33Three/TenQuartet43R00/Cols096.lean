module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column96 : cols[96]! = planes plans 96 := by
  rw [planes_of_ink rowPin43 (by decide : 96<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column97 : cols[97]! = planes plans 97 := by
  rw [planes_of_ink rowPin43 (by decide : 97<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column98 : cols[98]! = planes plans 98 := by
  rw [planes_of_ink rowPin43 (by decide : 98<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column99 : cols[99]! = planes plans 99 := by
  rw [planes_of_ink rowPin43 (by decide : 99<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
