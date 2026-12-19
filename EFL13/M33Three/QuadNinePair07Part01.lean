module
public import EFL13.M33Three.QuadNinePair07Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair07
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section23 : FourPair.chunk available (full D) 23 7 = true := Strips.chunk_strips (by decide +kernel)
theorem section30 : FourPair.chunk available (full D) 30 7 = true := Strips.chunk_strips (by decide +kernel)
theorem section37 : FourPair.chunk available (full D) 37 8 = true := Strips.chunk_strips (by decide +kernel)
theorem section45 : FourPair.chunk available (full D) 45 15 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair07
