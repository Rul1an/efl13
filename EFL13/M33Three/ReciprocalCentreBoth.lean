module
public import EFL13.M33Three.ReciprocalCentreEnd18
public import EFL13.M33Three.ReciprocalCentreEnd19
public import EFL13.M33Three.ReciprocalPanel54X553
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
open EFL13Geometry EFL13Completion Finset

structure SixPanels18 : Prop where
  p433 : Panel lev7 4 3 3
  p533 : Panel lev6 5 3 3
  p443 : Panel lev6 4 4 3
  p543 : Panel lev5 5 4 3
  p444 : Panel lev5 4 4 4
  p544 : Panel lev4 5 4 4

theorem fortyTwoFromSix {Q : Family} (p : SixPanels18) (lin : Linear Q)
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 18) :
    Colorable Q := fortyTwoFromSeven
      ⟨p.p433,p.p533,p.p443,p.p543,panel54x553,p.p444,p.p544⟩ lin sz cap t

theorem rows40and42 {Q : Family} (p : FourPanels19) (q : SixPanels18) (lin : Linear Q)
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
  · exact fortyFromFour p lin sz tight r.2.2.1
  exact fortyTwoFromSix q lin sz tight r.2.2.1

end EFL13M33Three.QuadNine.Walk10
