module
public import EFL13.M33Three.QuadNineMassSix15Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix15
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_75 : part8 available 12 (full D) 3 75 32 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_107 : part8 available 12 (full D) 3 107 56 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 1 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_1 : part8 available 12 (full D) 4 1 1 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix15
