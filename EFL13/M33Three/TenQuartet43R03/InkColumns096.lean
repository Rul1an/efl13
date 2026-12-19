module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R03.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet43R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn96 : fastCols[96]! = planes plans 96 := by
  rw [planes_of_ink inkPin (by decide : 96<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn97 : fastCols[97]! = planes plans 97 := by
  rw [planes_of_ink inkPin (by decide : 97<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn98 : fastCols[98]! = planes plans 98 := by
  rw [planes_of_ink inkPin (by decide : 98<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn99 : fastCols[99]! = planes plans 99 := by
  rw [planes_of_ink inkPin (by decide : 99<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn100 : fastCols[100]! = planes plans 100 := by
  rw [planes_of_ink inkPin (by decide : 100<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn101 : fastCols[101]! = planes plans 101 := by
  rw [planes_of_ink inkPin (by decide : 101<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn102 : fastCols[102]! = planes plans 102 := by
  rw [planes_of_ink inkPin (by decide : 102<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn103 : fastCols[103]! = planes plans 103 := by
  rw [planes_of_ink inkPin (by decide : 103<122)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R03
