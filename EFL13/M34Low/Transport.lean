module
public import EFL13.M34Low.Cover6
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

private theorem degrees_sum {P : Family} (gp : PairGraph P) :
    (∑ x : Fin 13, deg P x) = 2 * P.card := by
  have e := EFLShortQuadNine.double_count P (fun _ => 1)
  have every (L : Line) (hl : L ∈ P) : (∑ _x ∈ L, 1) = 2 := by simpa using gp L hl
  rw [sum_congr rfl every,sum_const,nsmul_eq_mul,Nat.cast_id] at e
  simpa [deg,incident,EFLShortQuadNine.star,mul_comm] using e

private def lift (e : Fin 6 ↪ Fin 13) (G : Finset (Finset (Fin 6))) : Family :=
  G.image (Finset.map e)

private theorem lift_card (e : Fin 6 ↪ Fin 13) (G : Finset (Finset (Fin 6))) :
    (lift e G).card = G.card := card_image_of_injective _ (map_injective e)

private theorem lift_incident (e : Fin 6 ↪ Fin 13) (G : Finset (Finset (Fin 6))) (x : Fin 6) :
    incident (lift e G) (e x) = lift e (incidentOn G x) := by
  ext L
  constructor
  · intro l
    obtain ⟨p,hp,rfl⟩ := mem_image.mp (mem_filter.mp l).1
    have mem : x ∈ p := by simpa using (mem_filter.mp l).2
    exact mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,mem⟩,rfl⟩
  · intro l
    obtain ⟨p,hp,rfl⟩ := mem_image.mp l
    obtain ⟨pg,xp⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨p,pg,rfl⟩,mem_map.mpr ⟨x,xp,rfl⟩⟩

/-- Two disjoint matchings whose removal leaves maximum degree two. -/
def Reserve (P R S : Family) : Prop :=
  R ⊆ P ∧ S ⊆ P ∧ Disjoint R S ∧
  ∀ x : Fin 13, deg R x ≤ 1 ∧ deg S x ≤ 1 ∧ deg (P \ (R ∪ S)) x ≤ 2

theorem six_hubs_no_other_pairs {P : Family} (gp : PairGraph P) (p12 : P.card = 12)
    (b6 : (hubs P).card = 6) {x : Fin 13} (hx : x ∉ hubs P) : deg P x = 0 := by
  let B := hubs P
  have b6' : B.card = 6 := b6
  have sumB : (∑ x ∈ B, deg P x) = 24 := by
    rw [sum_congr rfl (fun x hx => mem_hubs.mp hx),sum_const,nsmul_eq_mul,Nat.cast_id,b6']
    decide
  have b := sum_le_sum_of_subset (subset_univ (insert x B)) (f := deg P)
  have nx : x ∉ B := hx
  rw [sum_insert nx,sumB,degrees_sum gp,p12] at b
  omega

/-- All twelve pairs of a six-hub graph can be split using two reserved colors. -/
theorem six_hubs_reserve {P : Family} (gp : PairGraph P) (p12 : P.card = 12)
    (b6 : (hubs P).card = 6) : ∃ R S, Reserve P R S := by
  classical
  let B := hubs P
  have b6' : B.card = 6 := b6
  have off (x : Fin 13) (hx : x ∉ B) : deg P x = 0 := six_hubs_no_other_pairs gp p12 b6 hx
  have support (L : Line) (l : L ∈ P) : L ⊆ B := by
    intro x xl
    by_contra no
    have pos : 0 < deg P x := card_pos.mpr ⟨L,mem_filter.mpr ⟨l,xl⟩⟩
    have zero := off x no
    omega
  let eB : ↥B ≃ Fin 6 := (Fintype.equivFin ↥B).trans (finCongr ((Fintype.card_coe B).trans b6'))
  let e : Fin 6 ↪ Fin 13 := eB.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have em (i : Fin 6) : e i ∈ B := (eB.symm i).property
  have eb (x : Fin 13) (hx : x ∈ B) : ∃ i : Fin 6, e i = x := by
    obtain ⟨i,hi⟩ := eB.symm.surjective (⟨x,hx⟩ : ↥B)
    exact ⟨i,congrArg Subtype.val hi⟩
  let G := allEdges6.filter (fun L => L.map e ∈ P)
  have back : lift e G = P := by
    ext L
    constructor
    · intro hl
      obtain ⟨K,hK,rfl⟩ := mem_image.mp hl
      exact (mem_filter.mp hK).2
    · intro hl
      have inside := support L hl
      obtain ⟨x,y,ne,rfl⟩ := card_eq_two.mp (gp L hl)
      obtain ⟨i,ix⟩ := eb x (inside (by simp))
      obtain ⟨j,jy⟩ := eb y (inside (by simp))
      have neq : i ≠ j := by intro q; exact ne (ix.symm.trans ((congrArg e q).trans jy))
      have eq : ({i,j} : Finset (Fin 6)).map e = {x,y} := by simp [ix,jy]
      exact mem_image.mpr ⟨{i,j},mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,card_pair neq⟩,eq.symm ▸ hl⟩,eq⟩
  have pg : G.card = 12 := (lift_card e G).symm.trans (back ▸ p12)
  have pd (i : Fin 6) : (incidentOn G i).card = 4 := by
    rw [← lift_card e,← lift_incident,back]
    exact mem_hubs.mp (em i)
  obtain ⟨R,S,rG,sG,dis,limits⟩ := normalized_reserve (filter_subset _ _) pg pd
  have rG' : lift e R ⊆ P := by rw [← back]; exact image_subset_image rG
  have sG' : lift e S ⊆ P := by rw [← back]; exact image_subset_image sG
  have dis' : Disjoint (lift e R) (lift e S) := by
    apply disjoint_left.mpr
    intro L l m
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    obtain ⟨J,j,eq⟩ := mem_image.mp m
    obtain rfl := map_injective e eq
    exact disjoint_left.mp dis k j
  have residual : lift e (G \ (R ∪ S)) = P \ (lift e R ∪ lift e S) := by
    unfold lift at *
    rw [image_sdiff _ _ (map_injective e),image_union,back]
  refine ⟨lift e R,lift e S,rG',sG',dis',?_⟩
  intro x
  by_cases hx : x ∈ B
  · obtain ⟨i,rfl⟩ := eb x hx
    rw [← residual]
    simpa only [deg,lift_incident,lift_card] using limits i
  · have zero := off x hx
    have ra : deg (lift e R) x ≤ deg P x := card_le_card (filter_subset_filter _ rG')
    have sa : deg (lift e S) x ≤ deg P x := card_le_card (filter_subset_filter _ sG')
    have rr : deg (P \ (lift e R ∪ lift e S)) x ≤ deg P x :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    omega

end EFLM34Low
