module
public import EFL13.M34Low.Cover4
@[expose] public section

namespace EFLM34Low
open Finset EFL13Geometry EFLThreeFivesM25 EFLM32Low

def incidentToHub (P : Family) : Family := P.filter (fun L => (L ∩ hubs P).Nonempty)

theorem four_hubs_transport {P : Family} (gp : PairGraph P) (p12 : P.card = 12)
    (max4 : ∀ x : Fin 13, deg P x ≤ 4) (even : ∀ x : Fin 13, deg P x % 2 = 0)
    (b4 : (hubs P).card = 4) :
    ∃ (R S : Family) (X : Line), R ⊆ P ∧ S ⊆ P ∧ Disjoint R S ∧
      (∀ x : Fin 13, deg R x ≤ 1 ∧ deg S x ≤ 1 ∧ deg (incidentToHub P \ (R ∪ S)) x ≤ 2) ∧
      (∀ L ∈ incidentToHub P \ (R ∪ S), (L ∩ X).card = 1) := by
  classical
  obtain ⟨e,G,sub,card,back,d⟩ := normalize_pairs gp p12 max4 even (h := 4) (l := 4) b4 (by decide)
  obtain ⟨R,S,X,rG,sG,dis,limits,cross⟩ := normalized_reserve4 sub card d
  let A' := G \ inside G low4
  let A := incidentToHub P
  let r := liftEdges e R
  let s := liftEdges e S
  have rP : r ⊆ P := by rw [← back]; exact image_subset_image rG
  have sP : s ⊆ P := by rw [← back]; exact image_subset_image sG
  have dis' : Disjoint r s := by
    apply disjoint_left.mpr
    intro L l m
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    obtain ⟨J,j,eq⟩ := mem_image.mp m
    obtain rfl := map_injective e eq
    exact disjoint_left.mp dis k j
  have matchDeg (x : Fin 8) : deg P (e x) = if x.val < 4 then 4 else 2 := by
    rw [← back,deg,liftEdges_incident,liftEdges_card]
    exact d x
  have high (x : Fin 8) : e x ∈ hubs P ↔ x ∈ high4 := by
    rw [mem_hubs,matchDeg,high4_spec]
    split <;> simp_all
  have aLift : liftEdges e A' = A := by
    ext L
    constructor
    · intro l
      obtain ⟨K,k,rfl⟩ := mem_image.mp l
      obtain ⟨kg,no⟩ := mem_sdiff.mp k
      have ex : ∃ x ∈ K, x ∈ high4 := by
        by_contra! h
        have subL : K ⊆ low4 := by
          intro z hz
          rw [low4_spec]
          exact mem_sdiff.mpr ⟨mem_univ _,h z hz⟩
        exact no (mem_filter.mpr ⟨kg,subL⟩)
      obtain ⟨x,xk,xh⟩ := ex
      exact mem_filter.mpr ⟨back ▸ mem_image.mpr ⟨K,kg,rfl⟩,
        ⟨e x,mem_inter.mpr ⟨mem_map.mpr ⟨x,xk,rfl⟩,(high x).mpr xh⟩⟩⟩
    · intro l
      obtain ⟨lp,meet⟩ := mem_filter.mp l
      rw [← back] at lp
      obtain ⟨K,kg,rfl⟩ := mem_image.mp lp
      obtain ⟨x,hx⟩ := meet
      obtain ⟨xk,xb⟩ := mem_inter.mp hx
      obtain ⟨z,zk,rfl⟩ := mem_map.mp xk
      refine mem_image.mpr ⟨K,mem_sdiff.mpr ⟨kg,?_⟩,rfl⟩
      intro h
      have low := (mem_filter.mp h).2 zk
      rw [low4_spec] at low
      exact (mem_sdiff.mp low).2 ((high z).mp xb)
  have bd : A ⊆ P := filter_subset _ _
  have un : A' \ (R ∪ S) = G \ (inside G low4 ∪ (R ∪ S)) := by ext L; simp [A',and_assoc]
  have res : liftEdges e (G \ (inside G low4 ∪ (R ∪ S))) = A \ (r ∪ s) := by
    rw [← un]
    change (A' \ (R ∪ S)).image (Finset.map e) = _
    rw [image_sdiff _ _ (map_injective _),image_union]
    change liftEdges e A' \ (r ∪ s) = A \ (r ∪ s)
    rw [aLift]
  have allActive (x : Fin 13) (pos : 0 < deg P x) : ∃ z : Fin 8, e z = x := by
    obtain ⟨L,hL⟩ := card_pos.mp pos
    obtain ⟨hp,xl⟩ := mem_filter.mp hL
    rw [← back] at hp
    obtain ⟨K,km,rfl⟩ := mem_image.mp hp
    obtain ⟨z,_,e⟩ := mem_map.mp xl
    exact ⟨z,e⟩
  refine ⟨r,s,X.map e,rP,sP,dis',?_,?_⟩
  · intro x
    by_cases zero : deg P x = 0
    · have rB : deg r x ≤ deg P x := card_le_card (filter_subset_filter _ rP)
      have sB : deg s x ≤ deg P x := card_le_card (filter_subset_filter _ sP)
      have dB : deg (A \ (r ∪ s)) x ≤ deg P x :=
        card_le_card (filter_subset_filter _ (sdiff_subset.trans bd))
      change deg r x ≤ 1 ∧ deg s x ≤ 1 ∧ deg (A \ (r ∪ s)) x ≤ 2
      omega
    · obtain ⟨z,rfl⟩ := allActive x (Nat.pos_of_ne_zero zero)
      change deg r (e z) ≤ 1 ∧ deg s (e z) ≤ 1 ∧ deg (A \ (r ∪ s)) (e z) ≤ 2
      rw [← res]
      simpa only [deg,r,s,liftEdges_incident,liftEdges_card] using limits z
  · intro L l
    change L ∈ A \ (r ∪ s) at l
    rw [← res] at l
    obtain ⟨K,k,rfl⟩ := mem_image.mp l
    rw [← map_inter,card_map]
    exact cross K k

end EFLM34Low
