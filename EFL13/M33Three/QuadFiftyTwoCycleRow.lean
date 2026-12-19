module
public import EFL13.M33Three.QuadFiftyTwoAfterFour
public import EFL13.M33Three.CycleWordColours.Conclusion6
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Stars EFL13M33Three
theorem through_52_cycles {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 52) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480])) (large : ∀ r ∈ remaining36, CoreSol (decoded r))
    (small : ∀ r ∈ Balanced.low 9, CoreSol (decoded r)) : Colorable Q :=
  through_52_after_four sz cap lin cov lines two
    (fun _ ad ord ok => SixCycles.WordOrder.checked6 ad ord ok) away large small
end EFLTwoQuadTypes.Actual
