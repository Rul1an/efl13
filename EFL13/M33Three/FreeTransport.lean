module
public import EFL13.M33Three.FreeColour
@[expose] public section

namespace EFL13M33Three.FreeColour
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- A linear family is contained in the completed model once all its long lines
are identified in both directions. -/
theorem subset_model {F H : Family} (lin : Linear F) (sz : ∀ L ∈ F, 2 ≤ L.card)
    (cov : Covers H) (long : ∀ L, 3 ≤ L.card → (L ∈ F ↔ L ∈ H)) : F ⊆ H := by
  intro L hl
  by_cases large : 3 ≤ L.card
  · exact (long L large).mp hl
  have two : L.card = 2 := by have := sz L hl; omega
  obtain ⟨x,y,diff,eq⟩ := card_eq_two.mp two
  obtain ⟨M,hm,xm,ym⟩ := cov x y diff
  have sub : L ⊆ M := eq ▸ insert_subset xm (singleton_subset_iff.mpr ym)
  by_cases big : 3 ≤ M.card
  · have inF := (long M big).mpr hm
    by_cases same : L = M
    · exact same ▸ hm
    have le := lin L hl M inF same
    rw [inter_eq_left.mpr sub,two] at le
    omega
  · exact (eq_of_subset_of_card_le sub (by omega)) ▸ hm

theorem pull {F H : Family} (σ : Equiv.Perm (Fin 13)) (sub : permFamily σ F ⊆ H)
    {k : Nat} (paint : EFLCritical.Colorable H k) : EFLCritical.Colorable F k := by
  obtain ⟨c,bound,proper⟩ := paint
  refine ⟨fun L => c (L.map σ.toEmbedding),fun L hl => bound _ (sub (mem_image_of_mem _ hl)),?_⟩
  intro L hl M hm ne meet
  obtain ⟨x,hx⟩ := meet
  obtain ⟨xl,xm⟩ := mem_inter.mp hx
  exact proper _ (sub (mem_image_of_mem _ hl)) _ (sub (mem_image_of_mem _ hm))
    (fun eq => ne (map_injective σ.toEmbedding eq))
    ⟨σ x,mem_inter.mpr ⟨mem_map.mpr ⟨x,xl,rfl⟩,mem_map.mpr ⟨x,xm,rfl⟩⟩⟩

/-- Transport a palette of any size, even if the physical family omits pairs. -/
theorem from_long {F K H : Family} (σ : Equiv.Perm (Fin 13)) (lin : Linear F)
    (sz : ∀ L ∈ F, 2 ≤ L.card) (inc : K ⊆ F) (ex : ∀ L ∈ F, 3 ≤ L.card → L ∈ K)
    (cov : Covers H) (model : ∀ L, 3 ≤ L.card → (L ∈ permFamily σ K ↔ L ∈ H))
    {k : Nat} (paint : EFLCritical.Colorable H k) : EFLCritical.Colorable F k := by
  apply pull σ _ paint
  refine subset_model ?_ ?_ cov ?_
  · intro U hU V hV diff
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hU
    obtain ⟨M,hm,rfl⟩ := mem_image.mp hV
    simpa only [← map_inter,card_map] using lin L hl M hm (fun h => diff (h ▸ rfl))
  · intro U hU
    obtain ⟨L,hl,rfl⟩ := mem_image.mp hU
    simpa only [card_map] using sz L hl
  · intro U hU
    rw [← model U hU]
    constructor
    · intro h
      obtain ⟨L,hl,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (ex L hl (by simpa only [card_map] using hU))
    · intro h
      obtain ⟨L,hl,rfl⟩ := mem_image.mp h
      exact mem_image_of_mem _ (inc hl)
end EFL13M33Three.FreeColour
