module
public import EFL13.M33Three.QuadNinePair04Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair04
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section62 : FourPair.chunk available (full D) 62 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section65 : FourPair.chunk available (full D) 65 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section68 : FourPair.chunk available (full D) 68 6 = true := Strips.chunk_strips (by decide +kernel)
theorem section74 : FourPair.chunk available (full D) 74 8 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair04
