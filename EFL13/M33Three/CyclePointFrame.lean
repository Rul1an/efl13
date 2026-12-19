module
public import EFL13.M33Three.QuadEightForms
public import EFL13.M33Three.QuadSixABLabels
@[expose] public section

namespace EFL13M33Three.SixCycles
open EFL13Geometry EFL13RankSixCatalogue Outside Finset

/-- Extend the exterior graph numbering to all original points while putting
both quads in their designated positions. -/
theorem point_frame {A B : Line} (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (f : Fin 6 ↪ Fin 13) (out : univ.map f = (A ∪ B)ᶜ) :
    ∃ σ : Equiv.Perm (Fin 13), A.map σ.toEmbedding = line 15 ∧
      B.map σ.toEmbedding = line 120 ∧ ∀ i, σ (f i) = SixAB.outsidePt i := by
  let O := (A ∪ B)ᶜ
  let g (i : Fin 6) : ↥O := ⟨f i, by change f i ∈ (A ∪ B)ᶜ; rw [← out]; exact mem_map_of_mem f (mem_univ i)⟩
  have bij : Function.Bijective g := by
    constructor
    · exact fun _ _ h => f.injective (congrArg Subtype.val h)
    · intro x
      have hx := x.property
      change x.val ∈ (A ∪ B)ᶜ at hx
      rw [← out] at hx
      obtain ⟨i,_,hi⟩ := mem_map.mp hx
      exact ⟨i,Subtype.ext hi⟩
  let v := Equiv.ofBijective g bij
  have ab := card_sdiff_add_card_inter A B
  have ba := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at ba
  obtain ⟨σ,sa,sb,_,_,so⟩ := SixAB.label_quads a b meet
    ((A \ B).equivFinOfCardEq (by omega)) ((B \ A).equivFinOfCardEq (by omega)) v.symm
  refine ⟨σ,sa,sb,fun i => ?_⟩
  change σ (v i).val = SixAB.outsidePt i
  simpa only [Equiv.symm_apply_apply] using so (v i)

/-- The unique non-exterior point of each mixed triple is its edge label. -/
theorem edge_anchor {Q : Family} {O E : Line} (edge : E ∈ outsideEdges Q O) :
    ∃ x ∉ O, insert x E ∈ layer Q O 2 := by
  obtain ⟨T,ht,rfl⟩ := mem_image.mp edge
  have three : T.card = 3 := (mem_filter.mp (mem_filter.mp ht).1).2
  have two : (O ∩ T).card = 2 := (mem_filter.mp ht).2
  have sum := card_sdiff_add_card_inter T O
  rw [inter_comm T O] at sum
  obtain ⟨x,one⟩ := card_eq_one.mp (show (T \ O).card = 1 by omega)
  have xin : x ∈ T \ O := one ▸ mem_singleton_self x
  refine ⟨x,(mem_sdiff.mp xin).2,?_⟩
  have eq : insert x (O ∩ T) = T := by
    ext z
    constructor
    · intro h
      rcases mem_insert.mp h with rfl | both
      · exact (mem_sdiff.mp xin).1
      · exact (mem_inter.mp both).2
    · intro h
      by_cases inside : z ∈ O
      · exact mem_insert_of_mem (mem_inter.mpr ⟨inside,h⟩)
      · have rest := mem_sdiff.mpr ⟨h,inside⟩
        rw [one] at rest
        exact mem_insert.mpr (Or.inl (mem_singleton.mp rest))
  rwa [eq]

end EFL13M33Three.SixCycles
