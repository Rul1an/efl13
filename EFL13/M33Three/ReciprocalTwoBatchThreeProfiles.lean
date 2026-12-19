module
public import EFL13.M33Three.ReciprocalTwoBatchTwentyMix
public import EFL13.M33Three.ReciprocalTwoBatchSelective
public import EFL13.M33Three.ReciprocalPanel553
public import EFL13.M33Three.ReciprocalPanel555
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000
variable {Q : Family} {T : Line} {a b c : Fin 13}

namespace Selective
def threeRows : List Row := [(38, 18, 20, 0, 0),(40, 21, 19, 0, 0),(42, 24, 18, 0, 0)]
def otherRows := prior.filter fun row => decide (row ∉ threeRows)
theorem exactFifteen : otherRows = [(37, 18, 18, 1, 0),(39, 21, 17, 1, 0),(41, 24, 16, 1, 0),(43, 27, 15, 1, 0),(44, 27, 17, 0, 0),(45, 30, 14, 1, 0),(46, 30, 16, 0, 0),(47, 33, 13, 1, 0),(48, 33, 15, 0, 0),(49, 36, 12, 1, 0),(50, 36, 14, 0, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)] ∧ otherRows.length = 15 ∧ otherRows.Nodup ∧
    threeRows.Nodup ∧ (threeRows.all fun r => decide (r ∈ prior)) = true ∧
    (otherRows.all fun r => decide (r ∉ threeRows)) = true := by
  decide +kernel


theorem twentyOfThree (p443 : SepPanel lev7 4 4 3) (v444 : SepPanel lev6 4 4 4)
    (w444 : SepPanel lev5 4 4 4) (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 20) : Colorable Q :=
  twentyMix p443 v444 w444 panel553 panel555 lin sz cap t

theorem threeClosed (p : FinalMixJoint) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (mem : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ threeRows) : Colorable Q := by
  rcases List.mem_cons.mp mem with row|other
  · have eq := (show Q.card = 38 ∧ count Q 2 = 18 ∧ count Q 3 = 20 ∧ count Q 4 = 0 ∧ count Q 5 = 0 by
      simpa only [Prod.mk.injEq] using row)
    apply twentyOfThree p.extra7 p.extra6 p.p444 lin sz _ eq.2.2.1
    intro M h
    have := cap M h
    by_contra! big
    by_cases four : M.card = 4
    · have hp : 0 < count Q 4 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,four⟩⟩
      omega
    have hp : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,by omega⟩⟩
    omega
  exact rowsFinalMix p lin sz cap other

theorem allThree {P : Family → Prop} (tables : FiveRemaining)
    (rest : covers P otherRows) : covers P prior := by
  apply step (ys := threeRows) _ rest
  intro Q lin sz cap mem _
  exact threeClosed (useCommonFour tables) lin sz cap mem

end Selective
end EFL13M33Three.QuadNine.Walk10
