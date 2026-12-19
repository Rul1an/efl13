module
public import EFL13.M33Three.QuadNineMassSix18Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix18
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_0 : part8 available 12 (full D) 3 0 40 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_40 : part8 available 12 (full D) 3 40 65 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut4_0 : part8 available 12 (full D) 4 0 15 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_15 : part8 available 12 (full D) 4 15 11 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix18
