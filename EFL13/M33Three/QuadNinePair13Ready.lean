module
public import EFL13.M33Three.QuadNinePair13Part00
public import EFL13.M33Three.QuadNinePair13Part01
public import EFL13.M33Three.QuadNinePair13Part02
public import EFL13.M33Three.QuadNinePair13Part03
public import EFL13.M33Three.QuadNinePair13Part04
public import EFL13.M33Three.QuadNinePair13Part05
public import EFL13.M33Three.QuadNineMarkLink
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair13
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem last4432 : FourPair.later available (full D) 70 = true := by decide +kernel
theorem all4432 : FourPair.later available (full D) 0 = true :=
  (FourPair.through 0 3 section0 (FourPair.through 3 3 section3 (FourPair.through 6 3 section6 (FourPair.through 9 3 section9 (FourPair.through 12 3 section12 (FourPair.through 15 3 section15 (FourPair.through 18 3 section18 (FourPair.through 21 3 section21 (FourPair.through 24 2 section24 (FourPair.through 26 3 section26 (FourPair.through 29 3 section29 (FourPair.through 32 3 section32 (FourPair.through 35 3 section35 (FourPair.through 38 2 section38 (FourPair.through 40 2 section40 (FourPair.through 42 2 section42 (FourPair.through 44 3 section44 (FourPair.through 47 3 section47 (FourPair.through 50 3 section50 (FourPair.through 53 7 section53 (FourPair.through 60 10 section60 last4432)))))))))))))))))))))
theorem pair4432 : FourPair.Cover roots :=
  FourPair.certify ls ok free table all4432 tr
end EFL13M33Three.QuadNine.Stripe3.Pair13
