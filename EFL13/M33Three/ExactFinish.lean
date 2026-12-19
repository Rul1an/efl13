module
public import EFL13.M33Three.ExactTriples
public import EFL13.M31One.Check
@[expose] public section

namespace EFL13M33Three.Outside
open EFL13Geometry EFL13Completion EFL13RankSixCatalogue EFL13M33Stars Finset

/-- At the target triple count one colouring of just the missing pairs is sufficient. -/
theorem finish_at_count {t S} (filled : count S 3 = t)
    (painted : Colorable (completion S)) : ExactSol t S := by
  intro Q lin sz sub long eq
  have incl : tri S ⊆ tri Q := filter_subset_filter _ sub
  have same : tri S = tri Q := eq_of_subset_of_card_le incl (by
    change count Q 3 ≤ count S 3
    omega)
  apply EFL13Completion.restrict _ painted
  intro L hl
  by_cases old : L ∈ S
  · exact subset_completion S old
  · apply mem_union_right
    apply mem_missing.mpr
    have low := sz L hl
    have hi : L.card < 4 := by by_contra! h; exact old (long L hl h)
    have small : L.card = 2 := by
      by_contra h
      have three : L ∈ tri Q := mem_filter.mpr ⟨hl,by omega⟩
      rw [← same] at three
      exact old (mem_filter.mp three).1
    refine ⟨small,?_⟩
    intro A ha contain
    have ne : L ≠ A := fun h => old (h ▸ ha)
    have bound := lin L hl A (sub ha) ne
    rw [inter_eq_left.mpr contain,small] at bound
    omega

theorem exact_orbit (e : Equiv.Perm (Fin 13)) {t S T} (map : permFamily e S = T)
    (sol : ExactSol t T) : ExactSol t S := by
  intro Q lin sz req big eq
  apply colorable_of_permFamily e
  apply sol
  · intro A ha B hb ne
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    obtain ⟨M,hM,rfl⟩ := mem_image.mp hb
    simpa only [← map_inter,card_map] using lin L hL M hM (fun h => ne (h ▸ rfl))
  · intro A ha
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    simpa only [card_map] using sz L hL
  · rw [← map]
    exact image_mono _ req
  · intro A ha large
    obtain ⟨L,hL,rfl⟩ := mem_image.mp ha
    rw [← map]
    exact mem_image_of_mem _ (big _ hL (by simpa only [card_map] using large))
  · unfold count
    rw [EFLM31One.perm_filter e Q (·=3), permFamily, card_image_of_injective _ (map_injective _)]
    exact eq

end EFL13M33Three.Outside
