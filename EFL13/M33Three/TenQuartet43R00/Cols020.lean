module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column20 : cols[20]! = planes plans 20 := by
  rw [planes_of_ink rowPin43 (by decide : 20<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column21 : cols[21]! = planes plans 21 := by
  rw [planes_of_ink rowPin43 (by decide : 21<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column22 : cols[22]! = planes plans 22 := by
  rw [planes_of_ink rowPin43 (by decide : 22<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column23 : cols[23]! = planes plans 23 := by
  rw [planes_of_ink rowPin43 (by decide : 23<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
