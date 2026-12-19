module
public import EFL13.M33Three.QuadNinePair04Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair04
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section4 : FourPair.chunk available (full D) 4 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section5 : FourPair.chunk available (full D) 5 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section6 : FourPair.chunk available (full D) 6 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section7 : FourPair.chunk available (full D) 7 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair04
