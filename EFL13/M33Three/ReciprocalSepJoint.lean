module
public import EFL13.M33Three.ReciprocalSepRows
public import EFL13.M33Three.ReciprocalSepForty
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset Outside NineSplit
set_option maxHeartbeats 4800000

/-- A full certificate with last row 3 also handles the adjacent larger type
    after a permutation, since we only need two surviving colours on A. -/
theorem reuseLast {r : Rep} {c : ℕ} (h : Entry r 4 c 3) (le : c ≤ 4) :
    SepEntry r 4 4 c := by
  intro T A B C ls tr ra rb rc sa sb sc ab ac bc x y z
  have rot : Entry r 3 4 c := by
    intro D X Y Z rep t rx ry rz sx sy sz xy xz yz a b d
    obtain ⟨g,w,f,e,i⟩ := h D Y Z X rep t ry rz rx sy sz sx yz xy.symm xz.symm b d a
    exact ⟨g,w,i,f,e⟩
  obtain ⟨L,l⟩ := card_pos.mp (show 0 < A.card by omega)
  have incl := erase_subset L A
  obtain ⟨g,w,b,d,P,p,M,m,ne,u,f,nu,mu⟩ :=
    SepEntry.ofEntryAtLeastThree rot (by decide) (by omega)
      T (A.erase L) B C ls tr (ra.erase L) rb rc (incl.trans sa) sb sc
      (Disjoint.mono_left incl ab) (Disjoint.mono_left incl ac) bc
      (by rw [card_erase_of_mem l,x]) y z
  exact ⟨g,w,b,d,P,incl p,M,incl m,ne,u,f,nu,mu⟩

structure JointSep : Prop extends SepFour where
  extra7 : SepPanel lev7 4 4 3
  extra6 : SepPanel lev6 4 4 4

theorem rowsJoint {Q : Family} (p : JointSep) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 5)
    (row : (Q.card,count Q 2,count Q 3,count Q 4,count Q 5) ∈
      [(40,21,19,0,0),(42,24,18,0,0)]) : Colorable Q := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at row
  have tight (M) (h : M ∈ Q) : M.card ≤ 3 := by
    have := cap M h
    by_contra! big
    by_cases four : M.card = 4
    · have hp : 0 < count Q 4 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,four⟩⟩
      omega
    have hp : 0 < count Q 5 := card_pos.mpr ⟨M,mem_filter.mpr ⟨h,by omega⟩⟩
    omega
  rcases row with r|r
  · exact fortySep p.p433 p.extra7 p.p443 p.extra6 lin sz tight r.2.2.1
  exact fortyTwoSep p.toSepFour lin sz tight r.2.2.1

end EFL13M33Three.QuadNine.Walk10
