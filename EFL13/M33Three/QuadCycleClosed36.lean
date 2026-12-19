module
public import EFL13.M33Three.QuadThirtySixSeventeen
public import EFL13.M33Three.PairReversedVierVrij.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend12.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend18.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend19.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend30.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend31.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend35.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend38.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend40.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend43.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend44.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend45.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend46.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend53.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend56.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend57.Conclusion
public import EFL13.M33Three.PairReversedM36Snijdend60.Conclusion
public import EFL13.M33Three.QuadScoreColourAb
@[expose] public section
namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars
set_option maxHeartbeats 0
set_option maxRecDepth 8192
theorem colour_cycles_36 {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card ≤ 36) (two : count Q 4 = 2) : Colorable Q := by
  apply through_36_seventeen sz cap lin cov lines two EFLPairReversedVierVrij.complete
  · have eq : Balanced.high 17 = [roots1[12],roots1[18],roots1[19],roots1[30],roots1[31],roots1[35],roots1[38],roots1[40],roots1[43],roots1[44],roots1[45],roots1[46],roots1[53],roots1[56],roots1[57],roots1[60]] := by decide +kernel
    rw [eq]
    intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact EFLPairReversedM36Snijdend12.complete
    · exact EFLPairReversedM36Snijdend18.complete
    · exact EFLPairReversedM36Snijdend19.complete
    · exact EFLPairReversedM36Snijdend30.complete
    · exact EFLPairReversedM36Snijdend31.complete
    · exact EFLPairReversedM36Snijdend35.complete
    · exact EFLPairReversedM36Snijdend38.complete
    · exact EFLPairReversedM36Snijdend40.complete
    · exact EFLPairReversedM36Snijdend43.complete
    · exact EFLPairReversedM36Snijdend44.complete
    · exact EFLPairReversedM36Snijdend45.complete
    · exact EFLPairReversedM36Snijdend46.complete
    · exact EFLPairReversedM36Snijdend53.complete
    · exact EFLPairReversedM36Snijdend56.complete
    · exact EFLPairReversedM36Snijdend57.complete
    · exact EFLPairReversedM36Snijdend60.complete
  · have eq : Balanced.low 17 = [Sparse.s00003] := by decide +kernel
    rw [eq]
    intro r hr
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
    rcases hr with rfl
    · exact Score.colour_ab
end EFLTwoQuadTypes.Actual
