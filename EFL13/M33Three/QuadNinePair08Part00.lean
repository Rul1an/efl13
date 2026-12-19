module
public import EFL13.M33Three.QuadNinePair08Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair08
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section1 : FourPair.chunk available (full D) 1 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section2 : FourPair.chunk available (full D) 2 1 = true := Strips.chunk_strips (by decide +kernel)
theorem section3 : FourPair.chunk available (full D) 3 1 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair08
