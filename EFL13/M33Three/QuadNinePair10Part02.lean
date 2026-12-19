module
public import EFL13.M33Three.QuadNinePair10Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair10
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section26 : FourPair.chunk available (full D) 26 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section29 : FourPair.chunk available (full D) 29 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section32 : FourPair.chunk available (full D) 32 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section35 : FourPair.chunk available (full D) 35 2 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair10
