module
public import EFL13.M33Three.QuadNinePair03Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair03
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section90 : FourPair.chunk available (full D) 90 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section91 : FourPair.chunk available (full D) 91 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section93 : FourPair.chunk available (full D) 93 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section96 : FourPair.chunk available (full D) 96 3 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair03
