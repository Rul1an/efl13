module
public import EFL13.M33Three.Pasch54Frame
@[expose] public section

namespace EFL13M33Three.Pasch54
open EFL13Geometry EFL13RankSixCatalogue EFL13M33Stars Outside Finset

def outer (i : Fin 4) : Line := (univ.filter (fun j => i ∈ ends j)).image SixAB.outsidePt
def standardO : Line := univ.image SixAB.outsidePt

private theorem outer_masks : ∀ i, outer i = line (([7,25,42,52] : List Nat)[i.val]! * 128) := by decide +kernel

/-- Position the two quads and the four wholly exterior triples by one physical
permutation. The same map labels all six outside points. -/
theorem positions {Q : Family} (lin : Linear Q) {A B : Line}
    (a : A.card = 4) (b : B.card = 4) (meet : (A ∩ B).card = 1)
    {O : Line} (out : O = (A ∪ B)ᶜ) (size : O.card = 6)
    (four : (layer Q O 3).card = 4) (twice : ∀ p ∈ O, hits (layer Q O 3) p = 2) :
    ∃ σ : Equiv.Perm (Fin 13), A.map σ.toEmbedding = line 15 ∧ B.map σ.toEmbedding = line 120 ∧
      O.map σ.toEmbedding = standardO ∧ permFamily σ (layer Q O 3) = univ.image outer := by
  let D := layer Q O 3
  have inc : D ⊆ Q := fun _ h => (mem_filter.mp (mem_filter.mp h).1).1
  obtain ⟨u,v,incidence⟩ := coordinates lin inc four size twice
  let f : Fin 6 ↪ Fin 13 := v.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have covers : univ.map f = O := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,_,rfl⟩ := mem_map.mp hx
      exact (v.symm j).property
    · intro hx
      exact mem_map.mpr ⟨v ⟨x,hx⟩,mem_univ _,congrArg Subtype.val (v.symm_apply_apply _)⟩
  obtain ⟨σ,sa,sb,so⟩ := SixCycles.point_frame a b meet f (covers.trans out)
  have send (x : ↥O) : σ x.val = SixAB.outsidePt (v x) := by
    have eq : f (v x) = x.val := congrArg Subtype.val (v.symm_apply_apply x)
    exact (congrArg σ eq.symm).trans (so (v x))
  have inO (T : ↥D) : T.val ⊆ O := by
    have sz : T.val.card = 3 := (mem_filter.mp (mem_filter.mp T.property).1).2
    have three : (O ∩ T.val).card = 3 := (mem_filter.mp T.property).2
    exact inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
  have match_line (i : Fin 4) : (u i).val.map σ.toEmbedding = outer i := by
    ext z
    constructor
    · intro h
      obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      let p : ↥O := ⟨x,inO (u i) hx⟩
      exact mem_image.mpr ⟨v p,mem_filter.mpr ⟨mem_univ _,(incidence p i).mp hx⟩,(send p).symm⟩
    · intro h
      obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      let x := v.symm j
      have idx : v x = j := v.apply_symm_apply j
      apply mem_map.mpr
      refine ⟨x.val,(incidence x i).mpr (idx ▸ (mem_filter.mp hj).2),?_⟩
      exact (send x).trans (congrArg SixAB.outsidePt idx)
  refine ⟨σ,sa,sb,?_,?_⟩
  · rw [← covers,map_map,map_eq_image]
    change univ.image (fun i => σ (f i)) = univ.image SixAB.outsidePt
    exact image_congr (fun i _ => so i)
  · ext T
    constructor
    · intro h
      obtain ⟨L,hl,rfl⟩ := mem_image.mp h
      let l : ↥D := ⟨L,hl⟩
      have back : (u (u.symm l)).val = L := congrArg Subtype.val (u.apply_symm_apply l)
      exact mem_image.mpr ⟨u.symm l,mem_univ _,(match_line _).symm.trans (congrArg (fun S : Line => S.map σ.toEmbedding) back)⟩
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨(u i).val,(u i).property,match_line i⟩

end EFL13M33Three.Pasch54
