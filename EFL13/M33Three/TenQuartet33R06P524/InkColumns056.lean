module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R06P524.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R06P524
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn56 : fastCols[56]! = planes plans 56 := by
  rw [planes_of_ink inkPin (by decide : 56<57)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R06P524
