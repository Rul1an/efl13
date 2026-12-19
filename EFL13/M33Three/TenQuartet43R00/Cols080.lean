module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column80 : cols[80]! = planes plans 80 := by
  rw [planes_of_ink rowPin43 (by decide : 80<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column81 : cols[81]! = planes plans 81 := by
  rw [planes_of_ink rowPin43 (by decide : 81<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column82 : cols[82]! = planes plans 82 := by
  rw [planes_of_ink rowPin43 (by decide : 82<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column83 : cols[83]! = planes plans 83 := by
  rw [planes_of_ink rowPin43 (by decide : 83<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
