module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column40 : cols[40]! = planes plans 40 := by
  rw [planes_of_ink rowPin43 (by decide : 40<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column41 : cols[41]! = planes plans 41 := by
  rw [planes_of_ink rowPin43 (by decide : 41<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column42 : cols[42]! = planes plans 42 := by
  rw [planes_of_ink rowPin43 (by decide : 42<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column43 : cols[43]! = planes plans 43 := by
  rw [planes_of_ink rowPin43 (by decide : 43<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
