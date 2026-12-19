module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenTriangle44R13.Ink

@[expose] public section
namespace EFL13M33Three.TenTriangle44R13
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn32 : fastCols[32]! = planes plans 32 := by
  rw [planes_of_ink inkPin (by decide : 32<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn33 : fastCols[33]! = planes plans 33 := by
  rw [planes_of_ink inkPin (by decide : 33<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn34 : fastCols[34]! = planes plans 34 := by
  rw [planes_of_ink inkPin (by decide : 34<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn35 : fastCols[35]! = planes plans 35 := by
  rw [planes_of_ink inkPin (by decide : 35<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn36 : fastCols[36]! = planes plans 36 := by
  rw [planes_of_ink inkPin (by decide : 36<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn37 : fastCols[37]! = planes plans 37 := by
  rw [planes_of_ink inkPin (by decide : 37<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn38 : fastCols[38]! = planes plans 38 := by
  rw [planes_of_ink inkPin (by decide : 38<116)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn39 : fastCols[39]! = planes plans 39 := by
  rw [planes_of_ink inkPin (by decide : 39<116)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenTriangle44R13
