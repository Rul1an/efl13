module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R08.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet43R08
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn64 : fastCols[64]! = planes plans 64 := by
  rw [planes_of_ink inkPin (by decide : 64<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn65 : fastCols[65]! = planes plans 65 := by
  rw [planes_of_ink inkPin (by decide : 65<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn66 : fastCols[66]! = planes plans 66 := by
  rw [planes_of_ink inkPin (by decide : 66<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn67 : fastCols[67]! = planes plans 67 := by
  rw [planes_of_ink inkPin (by decide : 67<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn68 : fastCols[68]! = planes plans 68 := by
  rw [planes_of_ink inkPin (by decide : 68<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn69 : fastCols[69]! = planes plans 69 := by
  rw [planes_of_ink inkPin (by decide : 69<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn70 : fastCols[70]! = planes plans 70 := by
  rw [planes_of_ink inkPin (by decide : 70<124)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn71 : fastCols[71]! = planes plans 71 := by
  rw [planes_of_ink inkPin (by decide : 71<124)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R08
