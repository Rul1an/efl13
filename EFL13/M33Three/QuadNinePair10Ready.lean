module
public import EFL13.M33Three.QuadNinePair10Part00
public import EFL13.M33Three.QuadNinePair10Part01
public import EFL13.M33Three.QuadNinePair10Part02
public import EFL13.M33Three.QuadNinePair10Part03
public import EFL13.M33Three.QuadNinePair10Part04
public import EFL13.M33Three.QuadNineMarkLink
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair10
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem last4432 : FourPair.later available (full D) 66 = true := by decide +kernel
theorem all4432 : FourPair.later available (full D) 0 = true :=
  (FourPair.through 0 4 section0 (FourPair.through 4 3 section4 (FourPair.through 7 3 section7 (FourPair.through 10 4 section10 (FourPair.through 14 3 section14 (FourPair.through 17 3 section17 (FourPair.through 20 3 section20 (FourPair.through 23 3 section23 (FourPair.through 26 3 section26 (FourPair.through 29 3 section29 (FourPair.through 32 3 section32 (FourPair.through 35 2 section35 (FourPair.through 37 2 section37 (FourPair.through 39 2 section39 (FourPair.through 41 2 section41 (FourPair.through 43 3 section43 (FourPair.through 46 3 section46 (FourPair.through 49 7 section49 (FourPair.through 56 10 section56 last4432)))))))))))))))))))
theorem pair4432 : FourPair.Cover roots :=
  FourPair.certify ls ok free table all4432 tr
end EFL13M33Three.QuadNine.Stripe3.Pair10
