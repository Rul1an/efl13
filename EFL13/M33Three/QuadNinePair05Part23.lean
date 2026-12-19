module
public import EFL13.M33Three.QuadNinePair05Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair05
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section95 : FourPair.chunk available (full D) 95 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section97 : FourPair.chunk available (full D) 97 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section99 : FourPair.chunk available (full D) 99 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section101 : FourPair.chunk available (full D) 101 3 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair05
