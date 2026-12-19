module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column12 : cols[12]! = planes plans 12 := by
  rw [planes_of_ink rowPin43 (by decide : 12<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column13 : cols[13]! = planes plans 13 := by
  rw [planes_of_ink rowPin43 (by decide : 13<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column14 : cols[14]! = planes plans 14 := by
  rw [planes_of_ink rowPin43 (by decide : 14<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column15 : cols[15]! = planes plans 15 := by
  rw [planes_of_ink rowPin43 (by decide : 15<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
