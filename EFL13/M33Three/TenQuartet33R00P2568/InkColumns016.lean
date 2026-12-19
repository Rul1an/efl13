module
public import EFL13.Quick.TenRow
public import EFL13.M33Three.TenQuartet33R00P2568.Ink

@[expose] public section
namespace EFL13M33Three.TenQuartet33R00P2568
open EFL13Geometry EFL13M33Stars ExtraPalette Triangle Triangle.Packed
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem packedColumn16 : fastCols[16]! = planes plans 16 := by
  rw [planes_of_ink inkPin (by decide : 16<18)]
  exact inkPlanes_of_quick (by decide +kernel)
theorem packedColumn17 : fastCols[17]! = planes plans 17 := by
  rw [planes_of_ink inkPin (by decide : 17<18)]
  exact inkPlanes_of_quick (by decide +kernel)
end EFL13M33Three.TenQuartet33R00P2568
