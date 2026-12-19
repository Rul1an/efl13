module
public import EFL13.M33Three.QuadNinePair07Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair07
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 7 = true := Strips.chunk_strips (by decide +kernel)
theorem section7 : FourPair.chunk available (full D) 7 5 = true := Strips.chunk_strips (by decide +kernel)
theorem section12 : FourPair.chunk available (full D) 12 5 = true := Strips.chunk_strips (by decide +kernel)
theorem section17 : FourPair.chunk available (full D) 17 6 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair07
