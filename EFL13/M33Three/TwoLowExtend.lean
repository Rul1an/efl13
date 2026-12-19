module
public import EFL13.M33Three.TwoLow
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion EFLFan Finset
variable {Q : Family} {x y : Fin 13}

theorem spare (lin : Linear Q) (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3)
    (dx : degree Q x = 2) (h k : Fin 13) (top : ∀ p, p ≠ h → p ≠ k → degree Q p ≤ 3)
    (y z : Fin 13) : ∃ w, w ≠ x ∧ w ≠ y ∧ w ≠ z ∧ degree Q w ≤ 3 ∧ ({x,w} : Line) ∈ pairs Q := by
  obtain ⟨w,_,out⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert h (insert k (insert x (insert y (insert z (support Q x)))))).card < (univ : Line).card by
      have := card_insert_le h (insert k (insert x (insert y (insert z (support Q x)))))
      have := card_insert_le k (insert x (insert y (insert z (support Q x))))
      have := card_insert_le x (insert y (insert z (support Q x)))
      have := card_insert_le y (insert z (support Q x))
      have := card_insert_le z (support Q x)
      have := support_size lin x (by omega)
      rw [card_univ,Fintype.card_fin]; omega)
  simp only [mem_insert,not_or] at out
  obtain ⟨wh,wk,wx,wy,wz,wo⟩ := out
  refine ⟨w,wx,wy,wz,top w wh wk,mem_filter.mpr ⟨?_,by simp [Ne.symm wx]⟩⟩
  apply (forced_pair lin cov (Ne.symm wx)).mpr
  rintro ⟨T,ht,xt,wt,ge⟩
  exact wo (mem_biUnion.mpr ⟨T,mem_filter.mpr
    ⟨mem_filter.mpr ⟨ht,le_antisymm (cap _ ht) ge⟩,xt⟩,wt⟩)

theorem low_extend (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (ne : x ≠ y)
    (dx : degree Q x = 2) (dy : degree Q y = 2)
    (rest : ∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p)
    (h k : Fin 13) (top : ∀ p, p ≠ h → p ≠ k → degree Q p ≤ 3)
    (sixT : Six (tri Q)) : Colorable Q := by
  by_cases xy : ({x,y} : Line) ∈ pairs Q
  · have ok := add_pair (x:=x) (y:=y) sixT (by change degree Q x + degree Q y < 6; omega)
    exact finish_independent lin sz cap dx dy rest ok (subset_insert _ _)
      ⟨_,xy,mem_insert_self _ _,by simp⟩ ⟨_,xy,mem_insert_self _ _,by simp⟩ (fun _ => mem_insert_self _ _)
  obtain ⟨u,ux,uy,_,du,pu⟩ := spare lin cov cap dx h k top y y
  obtain ⟨v,_,vx,vu,dv,pv⟩ := spare lin cov cap dy h k top x u
  have one := add_pair (x:=x) (y:=u) sixT (by change degree Q x + degree Q u < 6; omega)
  have keep (p : Fin 13) (px : p ≠ x) (pu : p ≠ u) :
      atPt (insert {x,u} (tri Q)) p = atPt (tri Q) p := by
    rw [atPt,atPt,filter_insert]
    simp [px,pu]
  have two := add_pair (x:=y) (y:=v) one (by
    rw [keep y ne.symm uy.symm,keep v vx vu]
    change degree Q y + degree Q v < 6
    omega)
  exact finish_independent lin sz cap dx dy rest two
    ((subset_insert _ _).trans (subset_insert _ _))
    ⟨_,pu,mem_insert_of_mem (mem_insert_self _ _),by simp⟩
    ⟨_,pv,mem_insert_self _ _,by simp⟩ (fun h => (xy h).elim)
end EFL13M33Three.Outside.Regular
