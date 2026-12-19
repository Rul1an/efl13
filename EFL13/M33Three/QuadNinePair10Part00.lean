module
public import EFL13.M33Three.QuadNinePair10Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair10
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 4 = true := Strips.chunk_strips (by decide +kernel)
theorem section4 : FourPair.chunk available (full D) 4 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section7 : FourPair.chunk available (full D) 7 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section10 : FourPair.chunk available (full D) 10 4 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair10
