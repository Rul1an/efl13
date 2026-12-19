module
public import EFL13.M33Three.QuadNinePair16Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair16
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section60 : FourPair.chunk available (full D) 60 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section61 : FourPair.chunk available (full D) 61 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section62 : FourPair.chunk available (full D) 62 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section64 : FourPair.chunk available (full D) 64 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair16
