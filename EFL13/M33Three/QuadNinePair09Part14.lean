module
public import EFL13.M33Three.QuadNinePair09Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair09
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section64 : FourPair.chunk available (full D) 64 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section67 : FourPair.chunk available (full D) 67 4 = true := Strips.chunk_strips (by decide +kernel)
theorem section71 : FourPair.chunk available (full D) 71 11 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair09
