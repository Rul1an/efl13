module
public import EFL13.M33Three.QuadWeightedCentre
public import ClaudeM36.Centre
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

theorem pair_budget {Q : Family} (lin : Linear Q) (H : Line) :
    ∑ T ∈ tri Q, (H ∩ T).card.choose 2 ≤ H.card.choose 2 := by
  let sets (T : Line) := (H ∩ T).powersetCard 2
  have dis : (tri Q : Set Line).PairwiseDisjoint sets := by
    intro T ht S hs ne
    apply disjoint_left.mpr
    intro X hx hy
    obtain ⟨xt,two⟩ := mem_powersetCard.mp hx
    obtain ⟨xs,_⟩ := mem_powersetCard.mp hy
    have bound := card_le_card (show X ⊆ T ∩ S from fun x h =>
      mem_inter.mpr ⟨(mem_inter.mp (xt h)).2,(mem_inter.mp (xs h)).2⟩)
    have small := lin T (mem_filter.mp ht).1 S (mem_filter.mp hs).1 ne
    omega
  have sub : (tri Q).biUnion sets ⊆ H.powersetCard 2 := by
    intro X hx
    obtain ⟨T,_,ht⟩ := mem_biUnion.mp hx
    obtain ⟨hm,two⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨hm.trans inter_subset_left,two⟩
  have := card_le_card sub
  simpa only [card_biUnion dis,sets,card_powersetCard] using this

theorem outer_four {Q : Family} (lin : Linear Q) {O : Line} (six : O.card = 6) :
    (layer Q O 3).card ≤ 4 := by
  let F := layer Q O 3
  have eq : ClaudeM36.triples F = F := by
    ext T
    exact ⟨fun h => (mem_filter.mp h).1,fun h => mem_filter.mpr ⟨h,(mem_filter.mp (mem_filter.mp h).1).2⟩⟩
  have linear : Linear F := fun T ht S hs => lin T (mem_filter.mp (mem_filter.mp ht).1).1
      S (mem_filter.mp (mem_filter.mp hs).1).1
  have subset (T : Line) (ht : T ∈ F) : T ⊆ O := by
    have he : O ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by
      have := (mem_filter.mp ht).2
      have := (mem_filter.mp (mem_filter.mp ht).1).2
      omega)
    exact he ▸ inter_subset_left
  have bound (p : Fin 13) (hp : p ∈ O) : hits F p ≤ 2 := by
    have h := ClaudeM36.deg_le F linear p (O.erase p) (by
      intro T ht _ x hx
      rw [eq] at ht
      exact mem_erase.mpr ⟨ne_of_mem_erase hx,subset T ht (mem_of_mem_erase hx)⟩)
    rw [card_erase_of_mem hp,six,ClaudeM36.tdeg,eq] at h
    change 2 * hits F p ≤ 6-1 at h
    omega
  have le := sum_le_card_nsmul O (hits F) 2 bound
  change ∑ x ∈ O, hits (layer Q O 3) x ≤ _ at le
  rw [layer_sum,six] at le
  simp only [smul_eq_mul] at le
  omega

private theorem pointwise (j k : Nat) (positive : 1 ≤ j) (small : j ≤ 3) (le : k ≤ j) :
    1 + (if j=3 then k else 0) ≤ j-k + (if j=3 then 1 else 0) +
      k.choose 2 + (if j=1 then k else 0) := by
  have finite : ∀ (u v : Fin 4), 1 ≤ u.val → v.val ≤ u.val →
      1 + (if u.val=3 then v.val else 0) ≤ u.val-v.val + (if u.val=3 then 1 else 0) +
        v.val.choose 2 + (if u.val=1 then v.val else 0) := by decide +kernel
  exact finite ⟨j,by omega⟩ ⟨k,by omega⟩ positive le

theorem layer_incidence (Q : Family) (O H : Line) (j : Nat) :
    ∑ x ∈ H, hits (layer Q O j) x =
    ∑ T ∈ tri Q, if (O ∩ T).card = j then (H ∩ T).card else 0 := by
  rw [incidence_for,layer,sum_filter]

/-- Every pair of heavy points can contribute to at most one triple. -/
theorem subset_pressure {Q : Family} (lin : Linear Q) {O H : Line} (sub : H ⊆ O)
    (positive : ∀ T ∈ tri Q, 1 ≤ (O ∩ T).card) :
    (tri Q).card + ∑ x ∈ H, hits (layer Q O 3) x ≤
    ∑ x ∈ O \ H, degree Q x + (layer Q O 3).card + H.card.choose 2 +
      ∑ x ∈ H, hits (layer Q O 1) x := by
  have each (T : Line) (ht : T ∈ tri Q) := pointwise _ _ (positive T ht)
    ((card_le_card inter_subset_right).trans (mem_filter.mp ht).2.le)
    (card_le_card (show H ∩ T ⊆ O ∩ T from inter_subset_inter_right sub))
  have split (T : Line) : ((O \ H) ∩ T).card = (O ∩ T).card - (H ∩ T).card := by
    have eq : (O \ H) ∩ T = (O ∩ T) \ (H ∩ T) := by ext x; simp only [mem_sdiff,mem_inter]; tauto
    rw [eq,card_sdiff_of_subset (inter_subset_inter_right sub)]
  have sum := sum_le_sum each
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← split,← card_filter] at sum
  rw [incidence,layer_incidence,layer_incidence]
  change (tri Q).card + _ ≤ _ + (layer Q O 3).card + _ + _ at sum
  exact sum.trans (by have := pair_budget lin H; omega)

end EFL13M33Three.Outside
