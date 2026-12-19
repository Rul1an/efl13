module
public import EFL13.M33Three.QuadFiftyGeometry
public import EFL13.M33Three.NineMatchSolved
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three
theorem through_50_boundary {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 50) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Fifty.boundaryTargets, CoreSol (decoded r)) : Colorable Q :=
  through_50_of_exception sz cap lin cov lines two NineMatch.colour_exception away large small
end EFLTwoQuadTypes.Actual
