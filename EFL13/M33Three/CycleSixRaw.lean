module
public import EFL13.M33Three.CyclePointFrame
public import EFL13.M33Three.CycleWordLift
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset WordOrder

def ringPair (i : Fin 6) : Finset (Fin 6) := {i, i+1}
def ringLine (i : Fin 6) (a : Fin 7) : Line := {a.castLE (by decide),SixAB.outsidePt i,SixAB.outsidePt (i+1)}

private theorem ring_edges : ∀ i, ringPair i ∈ GraphBook.graph 21041 := by decide +kernel
private theorem inside : ∀ x : Fin 13, x ∈ line 15 ∪ line 120 → x.val < 7 := by decide +kernel
private theorem distinct : ∀ i j a b, ringLine i a = ringLine j b → i = j := by decide +kernel
private theorem clash : ∀ i a, 2 ≤ ((ringLine i a) ∩ (ringLine (i+1) a)).card := by decide +kernel
private theorem next_ne : ∀ i : Fin 6, i ≠ i+1 := by decide +kernel

/-- On a physical six-cycle, every exterior edge carries exactly one anchor.
Adjacent edge labels differ, and the resulting six lines exhaust all triples. -/
theorem six_labels {Q : Family} (lin : Linear Q) {A B : Line}
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    (six : count Q 3 = 6) (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ)
    (edges : (GraphBook.graph 21041).image (fun E => E.map f) = outsideEdges Q (A ∪ B)ᶜ) :
    ∃ (σ : Equiv.Perm (Fin 13)) (w : Fin 6 → Fin 7),
      A.map σ.toEmbedding = line 15 ∧ B.map σ.toEmbedding = line 120 ∧
      (∀ i, w i ≠ w (i+1)) ∧ permFamily σ (tri Q) = univ.image (fun i => ringLine i (w i)) := by
  classical
  obtain ⟨σ,sa,sb,so⟩ := point_frame a b meet f out
  have one (i : Fin 6) : ∃ c : Fin 7, ringLine i c ∈ permFamily σ (tri Q) := by
    have mem : (ringPair i).map f ∈ outsideEdges Q (A ∪ B)ᶜ := edges ▸ mem_image_of_mem _ (ring_edges i)
    obtain ⟨x,hx,valid⟩ := edge_anchor mem
    have xin : x ∈ A ∪ B := by by_contra n; exact hx (mem_compl.mpr n)
    have mapped := mem_map_of_mem σ.toEmbedding xin
    rw [map_union,sa,sb] at mapped
    let c : Fin 7 := ⟨(σ x).val,inside _ mapped⟩
    refine ⟨c,mem_image.mpr ⟨_,(mem_filter.mp valid).1,?_⟩⟩
    simp only [ringPair,map_insert,map_singleton,Equiv.coe_toEmbedding,so]
    rfl
  choose w hw using one
  have inj : Function.Injective (fun i => ringLine i (w i)) := fun i j h => distinct i j _ _ h
  have all : univ.image (fun i => ringLine i (w i)) ⊆ permFamily σ (tri Q) := by
    intro L h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact hw i
  have equal := eq_of_subset_of_card_le all (by
    rw [card_image_of_injective _ inj,permFamily,card_image_of_injective _ (map_injective _)]
    exact six.le)
  refine ⟨σ,w,sa,sb,?_,equal.symm⟩
  intro i same
  obtain ⟨T,ht,t⟩ := mem_image.mp (hw i)
  obtain ⟨S,hs,s⟩ := mem_image.mp (hw (i+1))
  have ne : T ≠ S := fun eq => next_ne i (inj (t.symm.trans ((congrArg (fun L : Line => L.map σ.toEmbedding) eq).trans s)))
  have cap := lin T (mem_filter.mp ht).1 S (mem_filter.mp hs).1 ne
  have sizes : ((ringLine i (w i)) ∩ (ringLine (i+1) (w (i+1)))).card ≤ 1 := by
    rw [← t,← s,← map_inter,card_map]
    exact cap
  rw [← same] at sizes
  have := clash i (w i)
  omega

end EFL13M33Three.SixCycles
