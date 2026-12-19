module
public import EFL13.M33Three.QuadNineMassSix12Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix12
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_36 : part8 available 12 (full D) 3 36 9 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_45 : part8 available 12 (full D) 3 45 11 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_56 : part8 available 12 (full D) 3 56 15 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_71 : part8 available 12 (full D) 3 71 70 = true := Strips.even_strips rfl (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix12
