module
public import EFL13.M33Three.QuadNinePair18Part00
public import EFL13.M33Three.QuadNinePair18Part01
public import EFL13.M33Three.QuadNineMarkLink
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Pair18
open Finset LL Route8
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem last4432 : FourPair.later available (full D) 30 = true := by decide +kernel
theorem all4432 : FourPair.later available (full D) 0 = true :=
  (FourPair.through 0 2 section0 (FourPair.through 2 2 section2 (FourPair.through 4 3 section4 (FourPair.through 7 4 section7 (FourPair.through 11 5 section11 (FourPair.through 16 14 section16 last4432))))))
theorem pair4432 : FourPair.Cover roots :=
  FourPair.certify ls ok free table all4432 tr
end EFL13M33Three.QuadNine.Stripe3.Pair18
