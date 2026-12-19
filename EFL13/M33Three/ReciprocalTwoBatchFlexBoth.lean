module
public import EFL13.M33Three.ReciprocalTwoBatchFlexForty
public import EFL13.M33Three.ReciprocalTwoBatchFlexLayer5
public import EFL13.M33Three.ReciprocalTwoBatchCommonEnd
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion
theorem mixPanels : FinalMixJoint :=
  ⟨⟨layer7v433,layer6v443,layer5v444,allCommonFour⟩,layer7v443,layer6v444⟩
theorem tripleEighteen {Q : Family} (lin : Linear Q)
    (sz : ∀ L ∈ Q, 2 ≤ L.card) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q :=
  fortyTwoFinalMix mixPanels.toFinalMixFour lin sz cap t
theorem closedFortyFortyTwo {Q : Family} (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈
      [(40,21,19,0,0),(42,24,18,0,0)]) : Colorable Q :=
  rowsFinalMix mixPanels lin sz cap row
end EFL13M33Three.QuadNine.Walk10
