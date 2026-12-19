module
public import EFL13.M33Three.QuadNinePair03Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair03
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section12 : FourPair.chunk available (full D) 12 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section13 : FourPair.chunk available (full D) 13 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section14 : FourPair.chunk available (full D) 14 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section15 : FourPair.chunk available (full D) 15 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair03
