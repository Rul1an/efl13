module
public import EFL13.Rank5Local.K8LineCount
@[expose] public section

namespace EFLK8LineCount
open Finset LL EFLK8Star EFL13Rank5

theorem shape (g : Space F) (hl : L ∈ F) (five : L.card = 5) (pairs : pairSystem F L) :
    countL F 5 = 1 ∧ countL F 4 = 0 := by
  have short (M : Line) (hm : M ∈ F) (ne : M ≠ L) : M.card ≤ 3 := by
    have meet := g.linear M hm L hl ne
    have part := card_sdiff_add_card_inter M L
    by_contra! h
    have outside : 2 ≤ (M \ L).card := by omega
    have hp : M ∈ Hp F L := mem_filter.mpr ⟨hm,.inr outside⟩
    have hc := (hp_cases hp).resolve_left ne
    have eq := pairs M (mem_union.mpr hc)
    omega
  constructor
  · apply card_eq_one.mpr
    refine ⟨L,?_⟩
    ext M
    simp only [mem_filter,mem_singleton]
    constructor
    · rintro ⟨hm,hc⟩
      by_contra ne
      have := short M hm ne
      omega
    · rintro rfl
      exact ⟨hl,five⟩
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro M h
    obtain ⟨hm,hc⟩ := mem_filter.mp h
    by_cases ne : M = L
    · subst M; omega
    · have := short M hm ne
      omega

end EFLK8LineCount
