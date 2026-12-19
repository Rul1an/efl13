module
public import EFL13.M33Three.QuadNinePair08Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair08
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section32 : FourPair.chunk available (full D) 32 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section33 : FourPair.chunk available (full D) 33 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section34 : FourPair.chunk available (full D) 34 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section35 : FourPair.chunk available (full D) 35 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair08
