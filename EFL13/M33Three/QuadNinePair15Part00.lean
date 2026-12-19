module
public import EFL13.M33Three.QuadNinePair15Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair15
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 4 = true := Strips.chunk_strips (by decide +kernel)
theorem section4 : FourPair.chunk available (full D) 4 4 = true := Strips.chunk_strips (by decide +kernel)
theorem section8 : FourPair.chunk available (full D) 8 5 = true := Strips.chunk_strips (by decide +kernel)
theorem section13 : FourPair.chunk available (full D) 13 4 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair15
