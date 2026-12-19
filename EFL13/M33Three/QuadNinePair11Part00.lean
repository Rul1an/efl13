module
public import EFL13.M33Three.QuadNinePair11Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair11
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 9 = true := Strips.chunk_strips (by decide +kernel)
theorem section9 : FourPair.chunk available (full D) 9 6 = true := Strips.chunk_strips (by decide +kernel)
theorem section15 : FourPair.chunk available (full D) 15 7 = true := Strips.chunk_strips (by decide +kernel)
theorem section22 : FourPair.chunk available (full D) 22 5 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair11
