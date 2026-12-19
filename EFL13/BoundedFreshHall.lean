module
public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic
@[expose] public section
namespace EFLPacking
open Finset
/-- The palette multiplicities after maximizing use of fresh colors guarantee a Hall extension.
The exceptional maximal round has more than twice the per-ray blocking bound. -/
theorem fresh_hall {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (allowed : I → Finset C) (used : C → ℕ) (u : ℕ)
    (room : Fintype.card I ≤ Fintype.card C)
    (small : ∀ i, u ≤ (allowed i).card)
    (miss : ∀ c, (univ.filter fun i => c ∉ allowed i).card ≤ u * used c)
    (fresh : (∀ c, used c ≤ 1) ∨ (∀ c, 1 ≤ used c))
    (budget : (∑ c, used c) + Fintype.card I ≤ 2*Fintype.card C + 1)
    (last : (∑ c, used c) + Fintype.card I = 2*Fintype.card C + 1 →
      2*u < Fintype.card I) :
    ∃ f : I → C, Function.Injective f ∧ ∀ i, f i ∈ allowed i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' allowed).mp
  intro s
  by_contra! h
  let U := s.biUnion allowed
  let M := (univ : Finset C) \ U
  have sm : s.card ≤ Fintype.card I := card_le_univ s
  have hm : M.card + U.card = Fintype.card C := by
    simpa [M] using card_sdiff_add_card_eq_card (subset_univ U)
  have short : U.card < s.card := h
  obtain ⟨i,hi⟩ := card_pos.mp (show 0<s.card by omega)
  have low : u < s.card := lt_of_le_of_lt ((small i).trans
    (card_le_card (subset_biUnion_of_mem allowed hi))) h
  have count (c) (hc : c ∈ M) : s.card ≤ u*used c := by
    apply le_trans _ (miss c)
    apply card_le_card
    intro x hx
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    exact fun e => (mem_sdiff.mp hc).2 (mem_biUnion.mpr ⟨x,hx,e⟩)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<M.card by omega)
  rcases fresh with once|positive
  · have cut := count z hz
    have := Nat.mul_le_mul_left u (once z)
    simp at this
    omega
  · have twice (c) (hc : c ∈ M) : 1+1 ≤ used c := by
      by_contra! h1
      have := Nat.mul_le_mul_left u (show used c ≤ 1 by omega)
      simp at this
      have := count c hc
      omega
    have copies (v : ℕ) (hv : ∀ c ∈ M, 1+v ≤ used c) :
        Fintype.card C + M.card*v ≤ ∑ c, used c := by
      calc Fintype.card C + M.card*v =
            ∑ c : C, (1+(if c ∈ M then v else 0)) := by
              simp [sum_add_distrib,Finset.sum_ite_mem]
           _ ≤ ∑ c, used c := sum_le_sum fun c _ => by
              by_cases hc : c ∈ M
              · simpa [hc] using hv c hc
              · simpa [hc] using positive c
    have bound := copies 1 twice
    simp at bound
    have equal : (∑ c, used c) + Fintype.card I = 2*Fintype.card C + 1 := by omega
    have large := last equal
    have sc : s.card = Fintype.card I := by omega
    have thrice (c) (hc : c ∈ M) : 1+2 ≤ used c := by
      by_contra! h2
      have mul := Nat.mul_le_mul_left u (show used c ≤ 2 by omega)
      have := count c hc
      omega
    have := copies 2 thrice
    omega
end EFLPacking
