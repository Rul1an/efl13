module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R00.Cols000

@[expose] public section
namespace EFL13M33Three.TenQuartet43R00
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem column64 : cols[64]! = planes plans 64 := by
  rw [planes_of_ink rowPin43 (by decide : 64<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column65 : cols[65]! = planes plans 65 := by
  rw [planes_of_ink rowPin43 (by decide : 65<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column66 : cols[66]! = planes plans 66 := by
  rw [planes_of_ink rowPin43 (by decide : 66<120)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem column67 : cols[67]! = planes plans 67 := by
  rw [planes_of_ink rowPin43 (by decide : 67<120)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R00
