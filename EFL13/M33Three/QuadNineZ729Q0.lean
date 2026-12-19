module
public import EFL13.M33Three.QuadNineZ729Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z729
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem cut3_0 : part8 available 12 (full D) 3 0 95 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 24 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_24 : part8 available 12 (full D) 4 24 10 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Z729
