module
public import EFL13.M33Three.QuadNineMassSix08Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix08
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut4_10 : part8 available 12 (full D) 4 10 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_12 : part8 available 12 (full D) 4 12 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_14 : part8 available 12 (full D) 4 14 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_16 : part8 available 12 (full D) 4 16 2 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix08
