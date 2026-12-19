module
public import EFL13.M33Three.QuadNinePair03Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair03
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section20 : FourPair.chunk available (full D) 20 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section21 : FourPair.chunk available (full D) 21 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section22 : FourPair.chunk available (full D) 22 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section23 : FourPair.chunk available (full D) 23 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair03
