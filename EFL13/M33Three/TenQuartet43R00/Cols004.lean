module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column4 : cols[4]! = planes plans 4 := by
  rw [planes_of_ink rowPin43 (by decide : 4<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column5 : cols[5]! = planes plans 5 := by
  rw [planes_of_ink rowPin43 (by decide : 5<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column6 : cols[6]! = planes plans 6 := by
  rw [planes_of_ink rowPin43 (by decide : 6<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column7 : cols[7]! = planes plans 7 := by
  rw [planes_of_ink rowPin43 (by decide : 7<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
