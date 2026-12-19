module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column32 : cols[32]! = planes plans 32 := by
  rw [planes_of_ink rowPin43 (by decide : 32<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column33 : cols[33]! = planes plans 33 := by
  rw [planes_of_ink rowPin43 (by decide : 33<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column34 : cols[34]! = planes plans 34 := by
  rw [planes_of_ink rowPin43 (by decide : 34<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column35 : cols[35]! = planes plans 35 := by
  rw [planes_of_ink rowPin43 (by decide : 35<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
