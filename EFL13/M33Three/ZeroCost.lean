module
public import EFL13.M33Three.ZeroEnd
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Zero
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T F : Line} {x y h : Fin 13}

theorem price (t : count Q 3 = 13) (r : ℕ)
    (bd : ∀ T ∈ tri Q, (∑ p ∈ T, degree Q p) + (low Q r ∩ T).card ≤ 10) :
    energy Q + (low Q r).card * r ≤ 130 := by
  have sm := sum_le_sum bd
  have point (p) (hp : p ∈ low Q r) : degree Q p = r := (mem_filter.mp hp).2
  change (tri Q).card = 13 at t
  rwa [sum_add_distrib,all_scores,← incidence,sum_congr rfl point,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,t] at sm

theorem ones (t : count Q 3 = 13) (flat : Flat Q) (top : ∀ p, degree Q p ≤ 4) :
    energy Q + (low Q 1).card * 1 ≤ 130 := by
  apply price t
  intro T ht
  have s := flat T ht
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := card_eq_three.mp (mem_filter.mp ht).2
  have cn : (low Q 1 ∩ T).card = ∑ x ∈ T, if degree Q x = 1 then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext; simp [low]; tauto
  rw [cn]
  have dp := top p
  have dq := top q
  have dr := top r
  simp only [eq,sum_insert (show p ∉ ({q,r} : Line) by simp [pq,pr]),
    sum_insert (show q ∉ ({r} : Line) by simp [qr]),sum_singleton] at s ⊢
  split_ifs <;> omega

theorem single_three (t : count Q 3 = 13) (flat : Flat Q) (top : ∀ p, degree Q p ≤ 4)
    (one : (low Q 3).card = 1) : energy Q + (low Q 3).card * 3 ≤ 130 := by
  apply price t
  intro T ht
  have s := flat T ht
  have le := card_le_card (inter_subset_left (s₁:=low Q 3) (s₂:=T))
  by_cases z : (low Q 3 ∩ T).card = 0
  · omega
  obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero z)
  obtain ⟨lo,pt⟩ := mem_inter.mp hp
  have dp := (mem_filter.mp lo).2
  obtain ⟨q,r,qr,eq⟩ := card_eq_two.mp
    (show (T.erase p).card = 2 by rw [card_erase_of_mem pt,(mem_filter.mp ht).2])
  have no (x) (hx : x ∈ T.erase p) : degree Q x ≠ 3 := by
    intro dx
    exact (mem_erase.mp hx).1 (card_le_one.mp one.le _ (mem_filter.mpr ⟨mem_univ _,dx⟩) _ lo)
  have := no q (by simp [eq])
  have := no r (by simp [eq])
  have := top q
  have := top r
  rw [← add_sum_erase _ _ pt,eq,sum_insert (by simp [qr]),sum_singleton] at s ⊢
  omega
end EFL13M33Three.Outside.Regular.Zero
