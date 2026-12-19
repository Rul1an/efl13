module
public import EFL13.M33Three.QuadNineMassSix04Table
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.MassSix04
open Finset LL Route8
set_option maxHeartbeats 15000000
set_option maxRecDepth 24576
theorem cut4_32 : part8 available 12 (full D) 4 32 4 = true := Strips.part8_strips (by decide +kernel)
theorem cut4_36 : part8 available 12 (full D) 4 36 3 = true := Strips.part8_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.MassSix04
