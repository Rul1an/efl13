module
public import EFL13.M33Three.QuadNinePair16Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair16
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section70 : FourPair.chunk available (full D) 70 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section71 : FourPair.chunk available (full D) 71 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section73 : FourPair.chunk available (full D) 73 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section75 : FourPair.chunk available (full D) 75 2 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair16
