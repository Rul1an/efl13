module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column60 : cols[60]! = planes plans 60 := by
  rw [planes_of_ink rowPin43 (by decide : 60<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column61 : cols[61]! = planes plans 61 := by
  rw [planes_of_ink rowPin43 (by decide : 61<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column62 : cols[62]! = planes plans 62 := by
  rw [planes_of_ink rowPin43 (by decide : 62<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column63 : cols[63]! = planes plans 63 := by
  rw [planes_of_ink rowPin43 (by decide : 63<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
