module
public import EFL13.M33Three.QuadSaturatedScore
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry Finset

def outsideEdges (Q : Family) (O : Line) := (layer Q O 2).image (fun T => O ∩ T)

/-- In the flat six-triple case, the exterior graph is simple and has degrees zero or two.
The isolated vertices are exactly the vertices with a single AB triple. -/
theorem six_cycle_geometry {Q : Family} (lin : Linear Q) {A B : Line}
    (ha : A ∈ Q) (hb : B ∈ Q) (a : A.card = 4) (b : B.card = 4)
    (meet : (A ∩ B).card = 1) (many : 6 ≤ count Q 3)
    (low : ∀ p ∈ (A ∪ B)ᶜ, degree Q p + hits (layer Q (A ∪ B)ᶜ 1) p ≤ 2) :
    let O := (A ∪ B)ᶜ
    tri Q = layer Q O 1 ∪ layer Q O 2 ∧
    (∀ E ∈ outsideEdges Q O, E ⊆ O ∧ E.card = 2) ∧
    (outsideEdges Q O).card = (layer Q O 2).card ∧
    ∀ p ∈ O, (hits (layer Q O 1) p = 1 ∧ hits (outsideEdges Q O) p = 0) ∨
      (hits (layer Q O 1) p = 0 ∧ hits (outsideEdges Q O) p = 2) := by
  let O := (A ∪ B)ᶜ
  obtain ⟨_,empty,flat⟩ := saturated_scores 2 lin ha hb a b meet many low
  obtain ⟨positive,_,_,_⟩ := layer_facts lin ha hb a b meet
  have partition : tri Q = layer Q O 1 ∪ layer Q O 2 := by
    ext T
    constructor
    · intro ht
      have lo : 1 ≤ (O ∩ T).card := positive T ht
      have hi := (card_le_card (inter_subset_right : O ∩ T ⊆ T)).trans (mem_filter.mp ht).2.le
      have ne : (O ∩ T).card ≠ 3 := by
        intro e
        have h : T ∈ layer Q O 3 := mem_filter.mpr ⟨ht,e⟩
        rw [empty] at h
        exact notMem_empty _ h
      by_cases one : (O ∩ T).card = 1
      · exact mem_union_left _ (mem_filter.mpr ⟨ht,one⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨ht,by omega⟩)
    · intro h
      exact (mem_union.mp h).elim (fun ha => (mem_filter.mp ha).1) (fun hb => (mem_filter.mp hb).1)
  have inject : Set.InjOn (fun T : Line => O ∩ T) ↑(layer Q O 2) := by
    intro T ht S hs eq
    change O ∩ T = O ∩ S at eq
    by_contra ne
    have sub : O ∩ T ⊆ T ∩ S := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).2,(mem_inter.mp (eq ▸ hx)).2⟩
    have cap := (card_le_card sub).trans (lin T (mem_filter.mp (mem_filter.mp ht).1).1
      S (mem_filter.mp (mem_filter.mp hs).1).1 ne)
    have size : (O ∩ T).card = 2 := (mem_filter.mp ht).2
    omega
  refine ⟨partition,?_,card_image_of_injOn inject,?_⟩
  · intro E hE
    obtain ⟨T,ht,rfl⟩ := mem_image.mp hE
    exact ⟨inter_subset_left,(mem_filter.mp ht).2⟩
  intro p hp
  have hit : hits (outsideEdges Q O) p = hits (layer Q O 2) p := by
    have same : ((layer Q O 2).filter (p ∈ ·)).image (fun T => O ∩ T) =
      (outsideEdges Q O).filter (p ∈ ·) := by
      ext E
      simp only [outsideEdges,mem_filter,mem_image]
      constructor
      · rintro ⟨T,⟨ht,pt⟩,rfl⟩
        exact ⟨⟨T,ht,rfl⟩,mem_inter.mpr ⟨hp,pt⟩⟩
      · rintro ⟨⟨T,ht,rfl⟩,pt⟩
        exact ⟨T,⟨ht,(mem_inter.mp pt).2⟩,rfl⟩
    unfold hits
    rw [← same,card_image_of_injOn]
    exact inject.mono (filter_subset _ _)
  have count : degree Q p = hits (layer Q O 1) p + hits (layer Q O 2) p := by
    unfold degree hits
    rw [partition,filter_union,card_union_of_disjoint]
    apply disjoint_left.mpr
    intro T h1 h2
    have n1 := (mem_filter.mp (mem_filter.mp h1).1).2
    have n2 := (mem_filter.mp (mem_filter.mp h2).1).2
    omega
  have sum : degree Q p + hits (layer Q O 1) p = 2 := flat p hp
  change (hits (layer Q O 1) p = 1 ∧ hits (outsideEdges Q O) p = 0) ∨
    (hits (layer Q O 1) p = 0 ∧ hits (outsideEdges Q O) p = 2)
  rw [hit]
  omega

end EFL13M33Three.Outside
