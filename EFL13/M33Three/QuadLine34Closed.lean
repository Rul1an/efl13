module
public import EFL13.M33Three.QuadLineRows
public import EFL13.M33Three.QuadStrictColours
public import EFL13.M33Three.PairReversedVierVrij.Conclusion
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion
theorem colour_at_34 {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card = 34) (two : count Q 4 = 2) : Colorable Q :=
  by_line_count .m34 sz cap lin cov lines two EFLPairReversedVierVrij.complete strict_colours
end EFLTwoQuadTypes.Actual
