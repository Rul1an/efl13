module
public import EFL13.M33Three.CycleFourRaw
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset WordOrder

private def wrap4 (a : Fin 7) : Fin 13 := a.castLE (by decide)
private theorem in_alpha : ∀ a, wrap4 a ∈ alphabet := by decide +kernel
private theorem lslot : ∀ a, SixAB.leftPt a ∈ ([0,1,2] : Word) := by decide +kernel
private theorem rslot : ∀ a, SixAB.rightPt a ∈ ([4,5,6] : Word) := by decide +kernel
private theorem lmask : ∀ i a, line4 i a =
    line (triple (wrap4 a) (SixAB.outsidePt (cycleVertex i)) (SixAB.outsidePt (cycleVertex (i+1)))) := by decide +kernel
private theorem cmask : ∀ i l r, cell4 i l r =
    line (triple (SixAB.leftPt l) (SixAB.rightPt r) (SixAB.outsidePt (i.castLE (by decide)))) := by decide +kernel
private theorem all2 : (univ : Finset (Fin 2)) = {0,1} := by decide +kernel
private theorem all4 : (univ : Finset (Fin 4)) = {0,1,2,3} := by decide +kernel
private theorem left_inj : Function.Injective SixAB.leftPt := by decide +kernel
private theorem right_inj : Function.Injective SixAB.rightPt := by decide +kernel

theorem four_word {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (six : count Q 3 = 6)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2)
    (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ)
    (edges : (GraphBook.graph 23040).image (fun E => E.map f) = outsideEdges Q (A ∪ B)ᶜ) :
    ∃ (σ : Equiv.Perm (Fin 13)) (w : Word), Admissible true w ∧ legal true w = true ∧
      permFamily σ (insert A (insert B (tri Q))) = decoded (fixed true w) := by
  obtain ⟨σ,l,r,v,sa,sb,apart,proper,eq⟩ := four_labels lin ha hb a b meet six low f out edges
  let w : Word := [SixAB.leftPt (l 0),SixAB.rightPt (r 0),SixAB.leftPt (l 1),SixAB.rightPt (r 1),
                   wrap4 (v 0),wrap4 (v 1),wrap4 (v 2),wrap4 (v 3)]
  refine ⟨σ,w,?_,?_,?_⟩
  · have l0 := lslot (l 0)
    have l1 := lslot (l 1)
    have r0 := rslot (r 0)
    have r1 := rslot (r 1)
    exact .cons l0 (.cons r0 (.cons l1 (.cons r1 (.cons (in_alpha _) (.cons (in_alpha _)
      (.cons (in_alpha _) (.cons (in_alpha _) .nil)))))))
  · have ne (i j : Fin 4) (succ : i+1=j) : wrap4 (v i) ≠ wrap4 (v j) := by
      subst j
      intro id
      exact proper i (Fin.ext (congrArg (fun z : Fin 13 => z.val) id))
    have n0 := ne 0 1 (by decide)
    have n1 := ne 1 2 (by decide)
    have n2 := ne 2 3 (by decide)
    have n3 := ne 3 0 (by decide)
    simp [w,legal,n0,n1,n2,n3]
    exact apart.imp (fun h eq => h (left_inj eq)) (fun h eq => h (right_inj eq))
  · change (insert A (insert B (tri Q))).image _ = _
    rw [image_insert,image_insert,sa,sb]
    change insert _ (insert _ (permFamily σ (tri Q))) = _
    rw [eq,all2,all4]
    simp only [image_insert,image_singleton,cmask,lmask,w,fixed,decoded,List.toFinset_cons,List.toFinset_nil,
      insert_union,singleton_union]
    rfl
end EFL13M33Three.SixCycles
