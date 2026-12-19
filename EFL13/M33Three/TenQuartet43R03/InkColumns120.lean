module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet43R03.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet43R03
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn120 : fastCols[120]! = planes plans 120 := by
  rw [planes_of_ink inkPin (by decide : 120<122)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn121 : fastCols[121]! = planes plans 121 := by
  rw [planes_of_ink inkPin (by decide : 121<122)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet43R03
