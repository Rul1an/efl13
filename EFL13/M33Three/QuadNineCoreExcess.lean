module
public import EFL13.M33Three.ShortWalkSeven
@[expose] public section

namespace EFL13M33Three.Outside.Regular.Core14
open EFL13Geometry EFL13Completion EFLFan Finset

theorem excess {Q S : Family} {H : Line} (sub : S ⊆ tri Q) (t : (tri Q).card = 14)
    (low : ∀ p, 3 ≤ degree Q p) (high : ∀ p, p ∈ H ↔ 4 ≤ (atPt S p).card) :
    H.card ≤ 3 ∧ (∀ p ∈ H, (atPt S p).card + H.card ≤ 7) ∧
    (H.card = 3 → ∀ p, degree Q p = if p ∈ H then 4 else 3) := by
  have total : ∑ p : Fin 13, degree Q p = 42 := by
    rw [incidence]
    simp only [univ_inter]
    have three (U : Line) (ht : U ∈ tri Q) : U.card = 3 := (mem_filter.mp ht).2
    rw [sum_congr rfl three, sum_const, smul_eq_mul, t]
  have mono (p : Fin 13) : (atPt S p).card ≤ degree Q p :=
    card_le_card (filter_subset_filter (p ∈ ·) sub)
  let need (p : Fin 13) := 3 + if p ∈ H then 1 else 0
  have bound (p : Fin 13) : need p ≤ degree Q p := by
    unfold need
    split
    · rename_i hp
      exact ((high p).mp hp).trans (mono p)
    · exact low p
  have cost : ∑ p : Fin 13, need p = 39 + H.card := by
    have eq : univ.filter (fun p => p ∈ H) = H := by ext; simp
    unfold need
    rw [sum_add_distrib, sum_const, smul_eq_mul, card_univ, Fintype.card_fin,
      ← card_filter, eq]
  have le := sum_le_sum (s := univ) (fun p _ => bound p)
  rw [cost, total] at le
  have room (p : Fin 13) : degree Q p + H.card ≤ need p + 3 := by
    have rest := sum_le_sum (s := univ.erase p) (fun q _ => bound q)
    rw [← add_sum_erase _ _ (mem_univ p)] at cost total
    omega
  refine ⟨by omega, ?_, ?_⟩
  · intro p hp
    have h := room p
    rw [show need p = 4 by simp [need, hp]] at h
    exact (Nat.add_le_add_right (mono p) _).trans h
  · intro n p
    have h := room p
    have b := bound p
    have e : degree Q p = need p := by omega
    rw [e]
    unfold need
    split <;> rfl

end EFL13M33Three.Outside.Regular.Core14
