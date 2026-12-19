module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P536.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P536
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn16 : fastCols[16]! = planes plans 16 := by
  rw [planes_of_ink inkPin (by decide : 16<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn17 : fastCols[17]! = planes plans 17 := by
  rw [planes_of_ink inkPin (by decide : 17<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn18 : fastCols[18]! = planes plans 18 := by
  rw [planes_of_ink inkPin (by decide : 18<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn19 : fastCols[19]! = planes plans 19 := by
  rw [planes_of_ink inkPin (by decide : 19<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn20 : fastCols[20]! = planes plans 20 := by
  rw [planes_of_ink inkPin (by decide : 20<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn21 : fastCols[21]! = planes plans 21 := by
  rw [planes_of_ink inkPin (by decide : 21<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn22 : fastCols[22]! = planes plans 22 := by
  rw [planes_of_ink inkPin (by decide : 22<112)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn23 : fastCols[23]! = planes plans 23 := by
  rw [planes_of_ink inkPin (by decide : 23<112)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P536
