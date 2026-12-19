module
public import EFL13.M33Three.CycleFourCells
public import EFL13.M33Three.CycleWordLift
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset WordOrder

def cycleVertex (i : Fin 4) : Fin 6 := ⟨2+i.val,by omega⟩
def cycleEdge (i : Fin 4) : Finset (Fin 6) := {cycleVertex i,cycleVertex (i+1)}
def line4 (i : Fin 4) (x : Fin 7) : Line := {x.castLE (by decide),SixAB.outsidePt (cycleVertex i),SixAB.outsidePt (cycleVertex (i+1))}
def cell4 (i : Fin 2) (l r : Fin 3) : Line := {SixAB.leftPt l,SixAB.rightPt r,SixAB.outsidePt (i.castLE (by decide))}
private theorem ring_edges : ∀ i, cycleEdge i ∈ GraphBook.graph 23040 := by decide +kernel
private theorem inside : ∀ x : Fin 13, x ∈ line 15 ∪ line 120 → x.val < 7 := by decide +kernel
private theorem left_slot : ∀ x ∈ line 15 \ line 120, ∃ l, x = SixAB.leftPt l := by decide +kernel
private theorem right_slot : ∀ x ∈ line 120 \ line 15, ∃ r, x = SixAB.rightPt r := by decide +kernel
private theorem diffRing : ∀ i j x y, line4 i x = line4 j y → i=j := by decide +kernel
private theorem diffCell : ∀ i j l r s t, cell4 i l r = cell4 j s t → i=j := by decide +kernel
private theorem apart : ∀ i j l r x, cell4 i l r ≠ line4 j x := by decide +kernel
private theorem colRing : ∀ i x, 2 ≤ ((line4 i x) ∩ (line4 (i+1) x)).card := by decide +kernel
private theorem colCell : ∀ l r, 2 ≤ ((cell4 0 l r) ∩ (cell4 1 l r)).card := by decide +kernel
private theorem next_ne : ∀ i : Fin 4, i ≠ i+1 := by decide +kernel

theorem four_labels {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (six : count Q 3 = 6)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2)
    (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ)
    (edges : (GraphBook.graph 23040).image (fun E => E.map f) = outsideEdges Q (A ∪ B)ᶜ) :
    ∃ (σ : Equiv.Perm (Fin 13)) (l r : Fin 2 → Fin 3) (v : Fin 4 → Fin 7),
      A.map σ.toEmbedding = line 15 ∧ B.map σ.toEmbedding = line 120 ∧
      (l 0 ≠ l 1 ∨ r 0 ≠ r 1) ∧ (∀ i, v i ≠ v (i+1)) ∧
      permFamily σ (tri Q) = univ.image (fun i => cell4 i (l i) (r i)) ∪
        univ.image (fun j => line4 j (v j)) := by
  classical
  obtain ⟨σ,sa,sb,so⟩ := point_frame a b meet f out
  have one (i : Fin 4) : ∃ c : Fin 7, line4 i c ∈ permFamily σ (tri Q) := by
    have mem : (cycleEdge i).map f ∈ outsideEdges Q (A ∪ B)ᶜ := edges ▸ mem_image_of_mem _ (ring_edges i)
    obtain ⟨x,hx,valid⟩ := edge_anchor mem
    have xin : x ∈ A ∪ B := by by_contra n; exact hx (mem_compl.mpr n)
    have mapped := mem_map_of_mem σ.toEmbedding xin
    rw [map_union,sa,sb] at mapped
    let c : Fin 7 := ⟨(σ x).val,inside _ mapped⟩
    refine ⟨c,mem_image.mpr ⟨_,(mem_filter.mp valid).1,?_⟩⟩
    simp only [cycleEdge,map_insert,map_singleton,Equiv.coe_toEmbedding,so]
    rfl
  have iso (i : Fin 2) : ∃ l r, cell4 i l r ∈ permFamily σ (tri Q) := by
    obtain ⟨x,y,h⟩ := four_cells lin ha hb a b meet six.ge low f out edges i
    have mx := mem_map_of_mem σ.toEmbedding x.property
    have my := mem_map_of_mem σ.toEmbedding y.property
    rw [map_sdiff,sa,sb] at mx my
    obtain ⟨l,hl⟩ := left_slot _ mx
    obtain ⟨r,hr⟩ := right_slot _ my
    exact ⟨l,r,mem_image.mpr ⟨_,h,by simpa only [map_insert,map_singleton,Equiv.coe_toEmbedding,so] using
      (show ({σ x.val,σ y.val,SixAB.outsidePt (i.castLE (by decide))} : Line) = cell4 i l r from by
        change σ x.val = _ at hl
        change σ y.val = _ at hr
        simp [cell4,hl,hr])⟩⟩
  choose v hv using one
  choose l r hr using iso
  let C := fun i => cell4 i (l i) (r i)
  let E := fun i => line4 i (v i)
  have hc : Function.Injective C := fun i j h => diffCell i j _ _ _ _ h
  have he : Function.Injective E := fun i j h => diffRing i j _ _ h
  have separate : Disjoint (univ.image C) (univ.image E) := by
    apply disjoint_left.mpr
    rintro M h₁ h₂
    obtain ⟨i,_,rfl⟩ := mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := mem_image.mp h₂
    exact apart i j _ _ _ hj.symm
  have sub : univ.image C ∪ univ.image E ⊆ permFamily σ (tri Q) := by
    intro M h
    rcases mem_union.mp h with u | u
    · obtain ⟨i,_,rfl⟩ := mem_image.mp u
      exact hr i
    · obtain ⟨i,_,rfl⟩ := mem_image.mp u
      exact hv i
  have equal := eq_of_subset_of_card_le sub (by
    rw [card_union_of_disjoint separate,card_image_of_injective _ hc,card_image_of_injective _ he,
      permFamily,card_image_of_injective _ (map_injective _)]
    exact six.le)
  have small {U V : Line} (hu : U ∈ permFamily σ (tri Q)) (hv : V ∈ permFamily σ (tri Q))
      (ne : U ≠ V) : (U ∩ V).card ≤ 1 := by
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hu
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hv
    rw [← map_inter,card_map]
    exact lin T (mem_filter.mp ht).1 S (mem_filter.mp hs).1 (fun e => ne (congrArg _ e))
  refine ⟨σ,l,r,v,sa,sb,?_,?_,equal.symm⟩
  · by_contra! h
    have bound := small (hr 0) (hr 1) (fun eq => (by decide : (0 : Fin 2) ≠ 1) (hc eq))
    rw [← h.1,← h.2] at bound
    have := colCell (l 0) (r 0)
    omega
  · intro i eq
    have bound := small (hv i) (hv (i+1)) (fun same => next_ne i (he same))
    rw [← eq] at bound
    have := colRing i (v i)
    omega

end EFL13M33Three.SixCycles
