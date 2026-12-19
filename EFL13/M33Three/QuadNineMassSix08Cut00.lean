module
public import EFL13.M33Three.QuadNineMassSix08Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix08
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_0 : part8 available 12 (full D) 3 0 9 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_9 : part8 available 12 (full D) 3 9 9 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_18 : part8 available 12 (full D) 3 18 8 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_26 : part8 available 12 (full D) 3 26 10 = true := Strips.even_strips rfl (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix08
