module
public import EFL13.M33Three.QuadNinePair06Part00
public import EFL13.M33Three.QuadNinePair06Part01
public import EFL13.M33Three.QuadNinePair06Part02
public import EFL13.M33Three.QuadNinePair06Part03
public import EFL13.M33Three.QuadNinePair06Part04
public import EFL13.M33Three.QuadNinePair06Part05
public import EFL13.M33Three.QuadNineMarkLink
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair06
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem last4432 : FourPair.later available (full D) 72 = true := by decide +kernel
theorem all4432 : FourPair.later available (full D) 0 = true :=
  (FourPair.through 0 3 section0 (FourPair.through 3 3 section3 (FourPair.through 6 3 section6 (FourPair.through 9 2 section9 (FourPair.through 11 2 section11 (FourPair.through 13 2 section13 (FourPair.through 15 2 section15 (FourPair.through 17 2 section17 (FourPair.through 19 2 section19 (FourPair.through 21 2 section21 (FourPair.through 23 2 section23 (FourPair.through 25 2 section25 (FourPair.through 27 2 section27 (FourPair.through 29 2 section29 (FourPair.through 31 2 section31 (FourPair.through 33 2 section33 (FourPair.through 35 3 section35 (FourPair.through 38 3 section38 (FourPair.through 41 3 section41 (FourPair.through 44 3 section44 (FourPair.through 47 3 section47 (FourPair.through 50 3 section50 (FourPair.through 53 4 section53 (FourPair.through 57 15 section57 last4432))))))))))))))))))))))))
theorem pair4432 : FourPair.Cover roots :=
  FourPair.certify ls ok free table all4432 tr
end EFL13M33Three.QuadNine.Stripe3.Pair06
