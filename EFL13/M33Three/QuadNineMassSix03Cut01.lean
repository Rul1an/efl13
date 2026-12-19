module
public import EFL13.M33Three.QuadNineMassSix03Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix03
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_32 : part8 available 12 (full D) 3 32 6 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_38 : part8 available 12 (full D) 3 38 8 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_46 : part8 available 12 (full D) 3 46 11 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_57 : part8 available 12 (full D) 3 57 42 = true := Strips.even_strips rfl (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix03
