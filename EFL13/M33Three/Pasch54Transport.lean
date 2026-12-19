module
public import EFL13.M33Three.Pasch54Match
public import EFL13.M33Three.Quad99Row
@[expose] public section

namespace EFL13M33Three.Pasch54
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Outside Finset

private theorem fixed_lines : ∀ a b c, decoded (fixed a b c) =
    insert (line 15) (insert (line 120) (base ∪ {mixed 0 a,mixed 1 b,mixed 2 c})) := by decide +kernel
private theorem all3 : (univ : Finset (Fin 3)) = {0,1,2} := by decide +kernel

theorem physical_word {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 7 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      7 + hits (layer Q (A ∪ B)ᶜ 3) p) :
    ∃ (σ : Equiv.Perm (Fin 13)) (i j k : Fin 7),
      permFamily σ (insert A (insert B (tri Q))) = decoded (fixed i j k) := by
  let O := (A ∪ B)ᶜ
  let D := layer Q O 3
  obtain ⟨num,four,empty,point⟩ := seven_flat lin ha hb a b meet many low
  obtain ⟨positive,_,_,size⟩ := layer_facts lin ha hb a b meet
  obtain ⟨σ,sa,sb,so,sd⟩ := positions lin a b meet (O := O) rfl size four (fun p hp => (point p hp).1)
  let G := permFamily σ (tri Q)
  have lg : Linear G := by
    intro L hl M hm ne
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hl
    obtain ⟨S,hs,rfl⟩ := mem_image.mp hm
    rw [← map_inter,card_map]
    exact lin T (mem_filter.mp ht).1 S (mem_filter.mp hs).1 (fun e => ne (congrArg _ e))
  have sub : base ⊆ G := by
    change univ.image outer ⊆ G
    rw [← sd]
    exact image_subset_image (filter_subset _ _)
  have shape (L) (hl : L ∈ G \ base) : L.card = 3 ∧ (standardO ∩ L).card = 2 := by
    obtain ⟨inG,notD⟩ := mem_sdiff.mp hl
    obtain ⟨T,ht,rfl⟩ := mem_image.mp inG
    have three := (mem_filter.mp ht).2
    have bound := card_le_card (inter_subset_right : O ∩ T ⊆ T)
    have pos := positive T ht
    change 1 ≤ (O ∩ T).card at pos
    have n1 : (O ∩ T).card ≠ 1 := by
      intro one
      have h : T ∈ layer Q O 1 := mem_filter.mpr ⟨ht,one⟩
      change layer Q O 1 = ∅ at empty
      rw [empty] at h
      exact notMem_empty _ h
    have n3 : (O ∩ T).card ≠ 3 := by
      intro h
      apply notD
      change _ ∈ univ.image outer
      rw [← sd]
      exact mem_image_of_mem _ (mem_filter.mpr ⟨ht,h⟩)
    rw [← so,← map_inter,card_map,card_map]
    exact ⟨three,by omega⟩
  have n : G.card = 7 := by
    change ((tri Q).image _).card = 7
    rw [card_image_of_injective _ (map_injective _)]
    exact num
  obtain ⟨v,eq⟩ := residual lg n sub shape
  refine ⟨σ,v 0,v 1,v 2,?_⟩
  change (insert A (insert B (tri Q))).image _ = _
  rw [fixed_lines,image_insert,image_insert,sa,sb]
  change insert _ (insert _ G) = _
  rw [eq,all3,image_insert,image_insert,image_singleton]

theorem from_palette {Q : Family} (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (two : count Q 4 = 2)
    {A B : Line} (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 7 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, 3 * (degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p) ≤
      7 + hits (layer Q (A ∪ B)ᶜ 3) p)
    (paint : ∀ i j k, EFLCritical.Colorable (decoded (ms i j k)) 13) : Colorable Q := by
  obtain ⟨σ,i,j,k,eq⟩ := physical_word lin ha hb a b meet many low
  let K := insert A (insert B (tri Q))
  have sub : K ⊆ Q := insert_subset ha (insert_subset hb (filter_subset _ _))
  have diff : A ≠ B := by rintro rfl; rw [inter_self,a] at meet; contradiction
  have old := TwoAnchors.long_in_two_quad_core cap two sub (mem_insert_self _ _)
    (mem_insert_of_mem (mem_insert_self _ _)) diff a b
  have big (L) (hl : L ∈ Q) (h : 3 ≤ L.card) : L ∈ K := by
    by_cases four : 4 ≤ L.card
    · exact old L hl four
    · exact mem_insert_of_mem (mem_insert_of_mem (mem_filter.mpr ⟨hl,by omega⟩))
  obtain ⟨c,bound,proper⟩ := MaskCompletion.transfer σ _ lin sz sub big eq (paint i j k)
  refine ⟨fun L => ⟨c L.val,bound _ L.property⟩,?_⟩
  intro L M ne meet same
  obtain ⟨x,xl,xm⟩ := meet
  exact proper _ L.property _ M.property (fun e => ne (Subtype.ext e)) ⟨x,mem_inter.mpr ⟨xl,xm⟩⟩ (congrArg Fin.val same)
end EFL13M33Three.Pasch54
