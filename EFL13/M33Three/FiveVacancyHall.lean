module
public import EFL13.M33Three.FiveVacancy
public import Mathlib.Combinatorics.Hall.Finite

@[expose] public section

namespace EFL13M33Three.Vacancy
open Finset
variable {I C : Type} [Fintype I] [DecidableEq C]

/-- Every singleton can take a different vacant point-colour cell.
For s=2 and e=1 a separate joint repair on U is used, also at s=3 and e=1. -/
theorem singletonHall (s e : ℕ) (two : 2 ≤ s)
    (cap : 4*e+3*Fintype.card I ≤ 6+s) (few : e ≤ 2)
    (opts : I → Finset C) (miss : I → ℕ)
    (shade : ∀ i, miss i ≤ 6)
    (lower : ∀ i, 3*s+3 ≤ (opts i).card+3*e+s+(if e=0 then 1 else 0)+miss i)
    (direct : e=0 → s=2 → ∀ i, 2 ≤ (opts i).card)
    (separate : e=1 → 4 ≤ s)
    (privateSum : (∑ i, miss i) ≤ 3*s+3 ∨ ∃ i, miss i < 6) :
    ∃ f : I → C, Function.Injective f ∧ ∀ i, f i ∈ opts i := by
  classical
  have large (i : I) : Fintype.card I ≤ (opts i).card ∨
      (s=3 ∧ e=0 ∧ Fintype.card I=3 ∧ (opts i).card=2 ∧ miss i=6) := by
    rcases shortage s e _ _ _ two cap few (shade i) (lower i) with h|h|h|h
    · exact .inl h
    · exact .inl (h.2.2.trans (direct h.1 h.2.1 i))
    · have := separate h.1
      omega
    · exact .inr h
  apply (all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro S
  rcases S.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
  · simp
  have sub (j) (h : j ∈ S) : (opts j).card ≤ (S.biUnion opts).card :=
    card_le_card (subset_biUnion_of_mem opts h)
  by_contra! small
  have n := card_le_univ S
  have h := (large i).resolve_left (by have := sub i hi; omega)
  have size : S.card = 3 := by have := sub i hi; omega
  have all : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega)
  have six (j : I) : miss j = 6 := by
    have := sub j (by rw [all];simp)
    exact ((large j).resolve_left (by omega)).2.2.2.2
  rcases privateSum with sum | ⟨j,hj⟩
  · simp_rw [six] at sum
    rw [sum_const,card_univ,smul_eq_mul] at sum
    omega
  · have := six j
    omega

/-- After serving a singleton at a point of U, match all three points
of U to different remaining shades for one empty anchor. -/
theorem emptyHall (opts : I → Finset C) (three : Fintype.card I = 3)
    (x : I) (one : 1 ≤ (opts x).card) (two : ∀ y, y ≠ x → 2 ≤ (opts y).card)
    (absent : ∀ c, ∃ y, c ∉ opts y) :
    ∃ f : I → C, Function.Injective f ∧ ∀ i, f i ∈ opts i := by
  classical
  apply (all_card_le_biUnion_card_iff_existsInjective' opts).mp
  intro S
  by_cases first : S ⊆ {x}
  · rcases S.eq_empty_or_nonempty with rfl|⟨y,hy⟩
    · simp
    have eq := mem_singleton.mp (first hy)
    subst y
    have l := card_le_card first
    rw [card_singleton] at l
    exact l.trans (one.trans (card_le_card (subset_biUnion_of_mem opts hy)))
  obtain ⟨y,hy,hx⟩ := not_subset.mp first
  have n := two y (fun e => hx (mem_singleton.mpr e))
  have sub := subset_biUnion_of_mem opts hy
  have bound := card_le_card sub
  by_contra! small
  have h := card_le_univ S
  have all : S = univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ];omega)
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (opts x).card by omega)
  obtain ⟨z,hz⟩ := absent c
  have ne : z ≠ x := by rintro rfl; exact hz hc
  have l := two z ne
  have sz : opts z = S.biUnion opts :=
    eq_of_subset_of_card_le (subset_biUnion_of_mem opts (by rw [all];simp)) (by omega)
  apply hz
  rw [sz]
  exact mem_biUnion.mpr ⟨x,by rw [all];simp,hc⟩

end EFL13M33Three.Vacancy
