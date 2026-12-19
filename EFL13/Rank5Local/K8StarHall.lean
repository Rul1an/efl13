module
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic
@[expose] public section

/-! # Twee ongebruikte ankers: de Hall-voorwaarde voor de twee sterren

Punten `Fin 8`, klassen `C`. `N c` is de verzameling punten waar klasse `c` nog ontbreekt.
`cc x` is het aantal gebruikte ankers met een paar door `x`. -/
namespace EFLTwoStars
open Finset

variable {C : Type*} [Fintype C]

/-- Dubbeltelling van de incidenties tussen `S` en de klassen. -/
theorem double_count (N : C → Finset (Fin 8)) (S : Finset (Fin 8)) :
    ∑ c, (N c ∩ S).card = ∑ x ∈ S, (univ.filter fun c => x ∈ N c).card := by
  classical
  calc ∑ c, (N c ∩ S).card = ∑ c, ∑ x ∈ S, if x ∈ N c then 1 else 0 := by
        apply sum_congr rfl
        intro c _
        rw [← card_filter, filter_mem_eq_inter, inter_comm]
    _ = ∑ x ∈ S, ∑ c, if x ∈ N c then 1 else 0 := sum_comm
    _ = ∑ x ∈ S, (univ.filter fun c => x ∈ N c).card := by
        apply sum_congr rfl
        intro x _
        rw [card_filter]

private theorem half_le (a : ℕ) (h : a ≤ 4) : a ≤ 2 * min 2 a := by
  rcases le_total a 2 with h2 | h2
  · rw [min_eq_right h2]; omega
  · rw [min_eq_left h2]; omega

private theorem two_thirds (a : ℕ) (h : a ≤ 3) : 2 * a ≤ 3 * min 2 a := by
  rcases le_total a 2 with h2 | h2
  · rw [min_eq_right h2]; omega
  · rw [min_eq_left h2]; omega

/-- **Stap 4, Hall-vorm.** Klassen missen hoogstens 4 punten, elk punt mist minstens
`3 + cc x` klassen, `cc x ≤ 3` en `Σ cc ≥ 16` (dat is `m ≤ 54`). Dan geldt voor elke `S`
dat `Σ_c min(2, |N c ∩ S|) ≥ 2|S|`. -/
theorem hall_phi (N : C → Finset (Fin 8)) (cc : Fin 8 → ℕ)
    (cap : ∀ c, (N c).card ≤ 4)
    (deg : ∀ x, 3 + cc x ≤ (univ.filter fun c => x ∈ N c).card)
    (top : ∀ x, cc x ≤ 3) (sum16 : 16 ≤ ∑ x, cc x) (S : Finset (Fin 8)) :
    2 * S.card ≤ ∑ c, min 2 (N c ∩ S).card := by
  classical
  have dc := double_count N S
  have lowD : ∑ x ∈ S, (3 + cc x) ≤ ∑ x ∈ S, (univ.filter fun c => x ∈ N c).card :=
    sum_le_sum fun x _ => deg x
  rw [sum_add_distrib, sum_const, smul_eq_mul] at lowD
  by_cases big : 4 ≤ S.card
  · have half : ∑ c, (N c ∩ S).card ≤ 2 * ∑ c, min 2 (N c ∩ S).card := by
      rw [mul_sum]
      exact sum_le_sum fun c _ =>
        half_le _ ((card_le_card inter_subset_left).trans (cap c))
    have comp := sum_add_sum_compl S cc
    have outside : ∑ x ∈ Sᶜ, cc x ≤ Sᶜ.card * 3 := by
      have h := sum_le_sum (fun x (_ : x ∈ Sᶜ) => top x)
      rwa [sum_const, smul_eq_mul] at h
    have cs : Sᶜ.card = 8 - S.card := by rw [card_compl, Fintype.card_fin]
    have sle : S.card ≤ 8 := by simpa using card_le_univ S
    omega
  · have third : 2 * ∑ c, (N c ∩ S).card ≤ 3 * ∑ c, min 2 (N c ∩ S).card := by
      rw [mul_sum, mul_sum]
      exact sum_le_sum fun c _ =>
        two_thirds _ (by have := card_le_card (inter_subset_right : N c ∩ S ⊆ S); omega)
    omega

end EFLTwoStars
