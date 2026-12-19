module
public import EFL13.M33Three.QuadNineMassSix21Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix21
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_56 : part8 available 12 (full D) 3 56 58 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_2 : part8 available 12 (full D) 4 2 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_4 : part8 available 12 (full D) 4 4 2 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix21
