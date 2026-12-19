module
public import EFL13.M33Three.QuadNinePair16Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair16
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section77 : FourPair.chunk available (full D) 77 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section79 : FourPair.chunk available (full D) 79 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section81 : FourPair.chunk available (full D) 81 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section84 : FourPair.chunk available (full D) 84 9 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair16
