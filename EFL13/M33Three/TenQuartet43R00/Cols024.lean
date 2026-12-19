module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column24 : cols[24]! = planes plans 24 := by
  rw [planes_of_ink rowPin43 (by decide : 24<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column25 : cols[25]! = planes plans 25 := by
  rw [planes_of_ink rowPin43 (by decide : 25<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column26 : cols[26]! = planes plans 26 := by
  rw [planes_of_ink rowPin43 (by decide : 26<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column27 : cols[27]! = planes plans 27 := by
  rw [planes_of_ink rowPin43 (by decide : 27<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
