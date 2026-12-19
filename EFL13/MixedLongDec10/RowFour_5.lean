module
public import EFL13.MixedLongDec10.Color505
@[expose] public section

namespace EFLMixedLong
open EFLOuter
open EFL13Geometry EFL13Completion
theorem colour505 {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card) (lin : EFL13Geometry.Linear Q)
    (shape : (Q.filter (4 ≤ ·.card)).image EFLMask.mask = core505.toFinset) : Colorable Q :=
  colour_of_domain sz lin shape hcs505 rootColor505
end EFLMixedLong
