module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn8 : fastCols[8]! = planes plans 8 := by
  rw [planes_of_ink inkPin (by decide : 8<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn9 : fastCols[9]! = planes plans 9 := by
  rw [planes_of_ink inkPin (by decide : 9<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn10 : fastCols[10]! = planes plans 10 := by
  rw [planes_of_ink inkPin (by decide : 10<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn11 : fastCols[11]! = planes plans 11 := by
  rw [planes_of_ink inkPin (by decide : 11<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn12 : fastCols[12]! = planes plans 12 := by
  rw [planes_of_ink inkPin (by decide : 12<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn13 : fastCols[13]! = planes plans 13 := by
  rw [planes_of_ink inkPin (by decide : 13<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn14 : fastCols[14]! = planes plans 14 := by
  rw [planes_of_ink inkPin (by decide : 14<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn15 : fastCols[15]! = planes plans 15 := by
  rw [planes_of_ink inkPin (by decide : 15<112)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
