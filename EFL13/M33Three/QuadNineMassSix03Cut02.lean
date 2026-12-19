module
public import EFL13.M33Three.QuadNineMassSix03Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix03
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_99 : part8 available 12 (full D) 3 99 42 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 3 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_3 : part8 available 12 (full D) 4 3 3 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_6 : part8 available 12 (full D) 4 6 2 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix03
