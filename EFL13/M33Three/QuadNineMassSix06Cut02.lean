module
public import EFL13.M33Three.QuadNineMassSix06Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix06
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut4_4 : part8 available 12 (full D) 4 4 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_6 : part8 available 12 (full D) 4 6 2 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_8 : part8 available 12 (full D) 4 8 3 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_11 : part8 available 12 (full D) 4 11 3 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix06
