module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn0 : fastCols[0]! = planes plans 0 := by
  rw [planes_of_ink inkPin (by decide : 0<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn1 : fastCols[1]! = planes plans 1 := by
  rw [planes_of_ink inkPin (by decide : 1<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn2 : fastCols[2]! = planes plans 2 := by
  rw [planes_of_ink inkPin (by decide : 2<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn3 : fastCols[3]! = planes plans 3 := by
  rw [planes_of_ink inkPin (by decide : 3<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn4 : fastCols[4]! = planes plans 4 := by
  rw [planes_of_ink inkPin (by decide : 4<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn5 : fastCols[5]! = planes plans 5 := by
  rw [planes_of_ink inkPin (by decide : 5<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn6 : fastCols[6]! = planes plans 6 := by
  rw [planes_of_ink inkPin (by decide : 6<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn7 : fastCols[7]! = planes plans 7 := by
  rw [planes_of_ink inkPin (by decide : 7<112)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
