module
public import EFL13.M33Three.QuadNineMassSix08Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix08
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_36 : part8 available 12 (full D) 3 36 8 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_44 : part8 available 12 (full D) 3 44 9 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_53 : part8 available 12 (full D) 3 53 13 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_66 : part8 available 12 (full D) 3 66 75 = true := Strips.even_strips rfl (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix08
