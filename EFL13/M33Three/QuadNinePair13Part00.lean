module
public import EFL13.M33Three.QuadNinePair13Table
public import EFL13.M33Three.QuadNineMarkScan
public import EFL13.M33Three.QuadNineStrips
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair13
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem section0 : FourPair.chunk available (full D) 0 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section3 : FourPair.chunk available (full D) 3 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section6 : FourPair.chunk available (full D) 6 3 = true := Strips.chunk_strips (by decide +kernel)
theorem section9 : FourPair.chunk available (full D) 9 3 = true := Strips.chunk_strips (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Pair13
