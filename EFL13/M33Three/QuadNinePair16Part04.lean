module
public import EFL13.M33Three.QuadNinePair16Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair16
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section16 : FourPair.chunk available (full D) 16 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section17 : FourPair.chunk available (full D) 17 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section18 : FourPair.chunk available (full D) 18 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section19 : FourPair.chunk available (full D) 19 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair16
