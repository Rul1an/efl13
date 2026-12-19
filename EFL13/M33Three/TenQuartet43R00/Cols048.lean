module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column48 : cols[48]! = planes plans 48 := by
  rw [planes_of_ink rowPin43 (by decide : 48<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column49 : cols[49]! = planes plans 49 := by
  rw [planes_of_ink rowPin43 (by decide : 49<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column50 : cols[50]! = planes plans 50 := by
  rw [planes_of_ink rowPin43 (by decide : 50<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column51 : cols[51]! = planes plans 51 := by
  rw [planes_of_ink rowPin43 (by decide : 51<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
