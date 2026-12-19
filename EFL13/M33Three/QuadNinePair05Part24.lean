module
public import EFL13.M33Three.QuadNinePair05Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair05
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section104 : FourPair.chunk available (full D) 104 5 = true := Strips.chunk_strips (by decide +kernel)
theorem section109 : FourPair.chunk available (full D) 109 8 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair05
