module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column28 : cols[28]! = planes plans 28 := by
  rw [planes_of_ink rowPin43 (by decide : 28<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column29 : cols[29]! = planes plans 29 := by
  rw [planes_of_ink rowPin43 (by decide : 29<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column30 : cols[30]! = planes plans 30 := by
  rw [planes_of_ink rowPin43 (by decide : 30<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column31 : cols[31]! = planes plans 31 := by
  rw [planes_of_ink rowPin43 (by decide : 31<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
