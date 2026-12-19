module
public import EFL13.M33Three.QuadNinePair04Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair04
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section48 : FourPair.chunk available (full D) 48 2 = true := Strips.chunk_strips (by decide +kernel)
theorem section50 : FourPair.chunk available (full D) 50 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section51 : FourPair.chunk available (full D) 51 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section52 : FourPair.chunk available (full D) 52 2 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair04
