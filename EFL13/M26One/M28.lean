module
public import EFL13.M26One.Result
@[expose] public section

namespace EFLM26OneQuad
open Finset EFL13Geometry EFL13Completion

/-- Every partial linear triple system on thirteen points has a 13-coloring. -/
theorem all_triples_colorable (T : Family) (lin : Linear T)
    (tri : ∀ L ∈ T, L.card = 3) : EFLCritical.Colorable T 13 := by
  apply triples_colorable_thirteen T lin tri
  have bound := sum_le_sum_of_subset (f := fun L : Line => L.card.choose 2) (subset_completion T)
  rw [pair_count (completion T) (linear_completion lin) (covers_completion T)] at bound
  have three (L : Line) (hl : L ∈ T) : L.card.choose 2 = 3 := by rw [tri L hl]; decide
  rw [sum_congr rfl three,sum_const,nsmul_eq_mul,Nat.cast_id] at bound
  omega

/-- Every exact rank-three space with at most five pairs has a 13-coloring. -/
theorem color_rank_three_few_pairs (Q : Family) (g : EFLLeeg15.Lineair Q)
    (cap : ∀ L ∈ Q, L.card ≤ 3) (p5 : count Q 2 ≤ 5) : Colorable Q := by
  apply lift_over_five_pairs Q g p5
  exact all_triples_colorable _ (fun L hL M hM ne => g.linear L (mem_filter.mp hL).1 M (mem_filter.mp hM).1 ne)
    (fun L hl => le_antisymm (cap L (mem_filter.mp hl).1) (mem_filter.mp hl).2)

/-- The exact twenty-eight-line p3, t25, q0, f0 profile. -/
theorem m28_p3_t25_q0_f0_colorable (Q : Family)
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q) (cover : Covers Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (p3 : count Q 2 = 3) (_t25 : count Q 3 = 25)
    (q0 : count Q 4 = 0) (f0 : count Q 5 = 0) : Colorable Q := by
  apply color_rank_three_few_pairs Q ⟨size,lin,cover⟩ ?_ (by omega)
  intro L hL
  by_contra! large
  have upper := cap L hL
  have absent (k : ℕ) (h : count Q k = 0) : L.card ≠ k := by
    intro e
    have pops : 0 < count Q k := card_pos.mpr ⟨L,mem_filter.mpr ⟨hL,e⟩⟩
    omega
  have neq4 := absent 4 q0
  have neq5 := absent 5 f0
  omega

end EFLM26OneQuad
