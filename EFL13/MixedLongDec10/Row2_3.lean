module
public import EFL13.MixedLongDec10.Color203
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion
theorem colour203 {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : EFL13Geometry.Linear Q)
    (shape : (Q.filter (4 ≤ ·.card)).image EFLMask.mask = core203.toFinset) : Colorable Q :=
  colour_of_domain sz lin shape hcs203 rootColor203
end EFLMixedLong
