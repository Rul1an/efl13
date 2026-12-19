module
public import EFL13.M33Three.ReciprocalTwoBatchNarrow17
public import EFL13.M33Three.ReciprocalTwoBatchNineFour
public import EFL13.M33Three.ReciprocalTwoBatchThreePairs
public import EFL13.M33Three.ReciprocalTwoBatchFreePair
public import EFL13.M33Three.ReciprocalTwoBatchPaintNine
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion Finset Regular
set_option maxHeartbeats 4800000
variable {Q : Family}

/-- The whole case of maximum triple degree at most four, with no colour assumptions. -/
theorem low17 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 17)
    (low : ∀ p, degree Q p ≤ 4) : Colorable Q := by
  obtain ⟨x,dx,reg⟩ := uniqueThree17 t low
  obtain ⟨many,y,X,Y,xy,hX,hY,px,py,dis⟩ := freePair (Q:=Q) ⟨sz,lin,cov⟩ cap x dx reg
  obtain ⟨c,ok,same⟩ := paintNine lin low dx px dis hX hY
  obtain ⟨P,sub,pc,f,good⟩ := threePairs x y dx reg many xy X Y hX hY px py c ok same
  exact nineFour lin sz cap x dx reg P sub pc f good

theorem largeOnly17 (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 17)
    (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ large17 := by
  obtain ⟨T,a,b,c,h,m⟩ := window17 lin t
  rcases m with i|u
  · exact ⟨T,a,b,c,h,i⟩
  exact (bad (low17 lin sz cov cap t u.1)).elim

end EFL13M33Three.Outside
