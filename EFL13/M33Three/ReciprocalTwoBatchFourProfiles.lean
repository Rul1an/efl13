module
public import EFL13.M33Three.ReciprocalTwoBatchSlimEnd
public import EFL13.M33Three.ReciprocalTwoBatchThreeProfiles
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 6000000

variable {Q : Family}
namespace Selective
def fourthRow : List Row := [(44, 27, 17, 0, 0)]
def fourteen := otherRows.filter fun row => decide (row ∉ fourthRow)
theorem exactFourteen : fourteen = [(37, 18, 18, 1, 0),(39, 21, 17, 1, 0),(41, 24, 16, 1, 0),(43, 27, 15, 1, 0),(45, 30, 14, 1, 0),(46, 30, 16, 0, 0),(47, 33, 13, 1, 0),(48, 33, 15, 0, 0),(49, 36, 12, 1, 0),(50, 36, 14, 0, 0),(51, 39, 11, 1, 0),(53, 42, 10, 1, 0),(55, 45, 9, 1, 0),(57, 48, 8, 1, 0)] ∧ fourteen.length = 14 ∧ fourteen.Nodup ∧
    fourthRow.Nodup ∧ (fourthRow.all fun r => decide (r ∈ otherRows)) = true ∧
    (fourteen.all fun r => decide (r ∉ fourthRow)) = true := by
  decide +kernel



theorem fourthClosed (closed : ∀ {R : Family}, Linear R → (∀ M ∈ R, 2 ≤ M.card) →
    (∀ M ∈ R, M.card ≤ 3) → count R 3 = 17 → Colorable R) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (mem : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈ fourthRow) : Colorable Q := by
  simp only [fourthRow,List.mem_singleton,Prod.mk.injEq] at mem
  apply closed lin sz _ mem.2.2.1
  intro M h
  have := cap M h
  by_contra! big
  by_cases four : M.card = 4
  · have hp : 0 < count Q 4 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,four⟩⟩
    omega
  have hp : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,by omega⟩⟩
  omega

theorem allFour {P : Family → Prop} (p : FinalMixJoint)
    (panels : WideTables17) (u : SlimPanel lev6 4 4) (v : SlimPanel lev5 5 4) (w : SlimPanel lev4 5 5)
    (rest : covers P fourteen) : covers P prior := by
  apply step (ys := threeRows)
  · intro R lin sz cap mem _
    exact threeClosed p lin sz cap mem
  apply step (ys := fourthRow) _ rest
  intro R lin sz cap mem _
  exact fourthClosed (fun lin sz cap cnt => seventeenFromTables panels u v w lin sz cap cnt) lin sz cap mem
end Selective
end EFL13M33Three.QuadNine.Walk10
