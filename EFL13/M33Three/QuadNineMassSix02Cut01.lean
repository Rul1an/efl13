module
public import EFL13.M33Three.QuadNineMassSix02Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix02
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut3_4 : part8 available 12 (full D) 3 4 1 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_5 : part8 available 12 (full D) 3 5 1 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_6 : part8 available 12 (full D) 3 6 1 = true := Strips.even_strips rfl (by decide +kernel)
theorem cut3_7 : part8 available 12 (full D) 3 7 1 = true := Strips.even_strips rfl (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix02
