module
public import EFL13.M33Three.QuadNinePair16Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair16
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section8 : FourPair.chunk available (full D) 8 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section9 : FourPair.chunk available (full D) 9 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section10 : FourPair.chunk available (full D) 10 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section11 : FourPair.chunk available (full D) 11 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair16
