module
public import EFL13.M33Three.CycleSixRaw
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset WordOrder

private def wrap (a : Fin 7) : Fin 13 := a.castLE (by decide)
private theorem in_alpha : ∀ a, wrap a ∈ alphabet := by decide +kernel
private theorem lmask : ∀ i a, ringLine i a =
    line (triple (wrap a) (SixAB.outsidePt i) (SixAB.outsidePt (i+1))) := by decide +kernel
private theorem all6 : (univ : Finset (Fin 6)) = {0,1,2,3,4,5} := by decide +kernel

/-- Turn the numbered physical ring into the six slots of the colour catalogue. -/
theorem six_word {Q : Family} (lin : Linear Q) {A B : Line}
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (six : count Q 3 = 6) (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ)
    (edges : (GraphBook.graph 21041).image (fun E => E.map f) = outsideEdges Q (A ∪ B)ᶜ) :
    ∃ (σ : Equiv.Perm (Fin 13)) (w : Word), Admissible false w ∧ legal false w = true ∧
      permFamily σ (insert A (insert B (tri Q))) = decoded (fixed false w) := by
  obtain ⟨σ,v,sa,sb,proper,eq⟩ := six_labels lin a b meet six f out edges
  let w : Word := [wrap (v 0),wrap (v 1),wrap (v 2),wrap (v 3),wrap (v 4),wrap (v 5)]
  refine ⟨σ,w,?_,?_,?_⟩
  · simp [w,Admissible,slots,List.forall₂_cons,in_alpha]
  · have ne (i j : Fin 6) (succ : i+1=j) : wrap (v i) ≠ wrap (v j) := by
      intro id
      subst j
      exact proper i (Fin.ext (congrArg (fun z : Fin 13 => z.val) id))
    have n0 := ne 0 1 (by decide)
    have n1 := ne 1 2 (by decide)
    have n2 := ne 2 3 (by decide)
    have n3 := ne 3 4 (by decide)
    have n4 := ne 4 5 (by decide)
    have n5 := ne 5 0 (by decide)
    simp [w,legal,n0,n1,n2,n3,n4,n5]
  · change (insert A (insert B (tri Q))).image _ = _
    rw [image_insert,image_insert,sa,sb]
    change insert _ (insert _ (permFamily σ (tri Q))) = _
    rw [eq,all6]
    simp only [image_insert,image_singleton,lmask,w,fixed,decoded,
      List.toFinset_cons,List.toFinset_nil]
    rfl

end EFL13M33Three.SixCycles
