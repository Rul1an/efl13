module
public import EFL13.M33Three.QuadNineMassSix16Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix16
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_0 : part8 available 12 (full D) 3 0 34 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_34 : part8 available 12 (full D) 3 34 68 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 12 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_12 : part8 available 12 (full D) 4 12 8 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix16
