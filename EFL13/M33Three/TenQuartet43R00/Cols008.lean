module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column8 : cols[8]! = planes plans 8 := by
  rw [planes_of_ink rowPin43 (by decide : 8<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column9 : cols[9]! = planes plans 9 := by
  rw [planes_of_ink rowPin43 (by decide : 9<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column10 : cols[10]! = planes plans 10 := by
  rw [planes_of_ink rowPin43 (by decide : 10<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column11 : cols[11]! = planes plans 11 := by
  rw [planes_of_ink rowPin43 (by decide : 11<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
