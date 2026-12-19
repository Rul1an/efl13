module
public import EFL13.M33Three.QuadNineZ700Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Z700
open Finset LL Route8
set_option maxHeartbeats 8200000
set_option maxRecDepth 16384
theorem cut3_0 : part8 available 12 (full D) 3 0 91 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 18 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_18 : part8 available 12 (full D) 4 18 6 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Z700
