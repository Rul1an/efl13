module
public import EFL13.M33Three.ReciprocalTwoBatchCommonEnd
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion
structure FiveRemaining : Prop where
  s7433 : SepPanel lev7 4 3 3
  s7443 : SepPanel lev7 4 4 3
  s6443 : SepPanel lev6 4 4 3
  s6444 : SepPanel lev6 4 4 4
  s5444 : SepPanel lev5 4 4 4

theorem useCommonFour (h : FiveRemaining) : FinalMixJoint :=
  ⟨⟨h.s7433,h.s6443,h.s5444,allCommonFour⟩,h.s7443,h.s6444⟩

theorem rowsWithFive {Q : Family} (h : FiveRemaining) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈
      [(40,21,19,0,0),(42,24,18,0,0)]) : Colorable Q :=
  rowsFinalMix (useCommonFour h) lin sz cap row
end EFL13M33Three.QuadNine.Walk10
