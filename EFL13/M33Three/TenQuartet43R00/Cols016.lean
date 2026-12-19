module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column16 : cols[16]! = planes plans 16 := by
  rw [planes_of_ink rowPin43 (by decide : 16<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column17 : cols[17]! = planes plans 17 := by
  rw [planes_of_ink rowPin43 (by decide : 17<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column18 : cols[18]! = planes plans 18 := by
  rw [planes_of_ink rowPin43 (by decide : 18<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column19 : cols[19]! = planes plans 19 := by
  rw [planes_of_ink rowPin43 (by decide : 19<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
