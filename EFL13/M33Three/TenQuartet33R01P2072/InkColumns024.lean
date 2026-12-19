module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R01P2072.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R01P2072
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn24 : fastCols[24]! = planes plans 24 := by
  rw [planes_of_ink inkPin (by decide : 24<25)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R01P2072
