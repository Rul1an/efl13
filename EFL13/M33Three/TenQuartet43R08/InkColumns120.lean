module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R08.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn120 : fastCols[120]! = planes plans 120 := by
  rw [planes_of_ink inkPin (by decide : 120<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn121 : fastCols[121]! = planes plans 121 := by
  rw [planes_of_ink inkPin (by decide : 121<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn122 : fastCols[122]! = planes plans 122 := by
  rw [planes_of_ink inkPin (by decide : 122<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn123 : fastCols[123]! = planes plans 123 := by
  rw [planes_of_ink inkPin (by decide : 123<124)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R08
