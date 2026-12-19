module
public import EFL13.M33Three.SingleLeaves
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Single
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family} {x h k : Fin 13} {T : Line}

theorem two_high (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (dx : degree S x = 2) : 2 ≤ (high S).card := by
  obtain ⟨A,B,ne,eq⟩ := card_eq_two.mp (show ((tri S).filter (x ∈ ·)).card = 2 from dx)
  have both (T) (ht : T ∈ ({A,B} : Family)) :
      T ∈ S ∧ x ∈ T ∧ ∃ p ∈ T, p ≠ x ∧ p ∈ high S := by
    rw [← eq,mem_filter,tri_sub sub] at ht
    obtain ⟨st,xt⟩ := ht
    refine ⟨st,xt,?_⟩
    by_contra! no
    have le := sum_le_sum (s:=T.erase x) fun p hp => show degree S p ≤ 3 from by
      obtain ⟨px,pt⟩ := mem_erase.mp hp
      have n : ¬4 ≤ degree S p := fun d => no p pt px (mem_filter.mpr ⟨mem_univ _,d⟩)
      omega
    rw [sum_const,smul_eq_mul,card_erase_of_mem xt,(mem_filter.mp (sub st)).2] at le
    have sc := touch_score lin sub st
    rw [← add_sum_erase _ _ xt,dx] at sc
    have := crit.large T st
    omega
  obtain ⟨sa,xa,p,pa,px,hp⟩ := both A (by simp)
  obtain ⟨sb,xb,q,qb,_,hq⟩ := both B (by simp)
  by_contra! lt
  have pq := card_le_one.mp (show (high S).card ≤ 1 by omega) p hp q hq
  exact px (lone_inter lin (sub sa) (sub sb) ne xa xb pa (pq.symm ▸ qb))

theorem twos (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (small : S.card ≤ 13) (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2) :
    (low S 2).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra ne
  have dp := (mem_filter.mp hp).2
  have dq := (mem_filter.mp hq).2
  obtain ⟨a,b,ab,he⟩ := card_eq_two.mp (le_antisymm hh (two_high lin sub crit dp))
  have highs (z) : degree S z = 4 ↔ z = a ∨ z = b := by
    have eq := Finset.ext_iff.mp he z
    simp only [high,mem_filter,mem_univ,true_and,mem_insert,mem_singleton] at eq
    have := cap z
    omega
  have ls : Linear S := fun A ha B hb => lin A (mem_filter.mp (sub ha)).1 B (mem_filter.mp (sub hb)).1
  have n : count S 3 ≤ 13 := by change (tri S).card ≤ 13; rwa [tri_sub sub]
  have cs : Critical (tri S) := by rwa [tri_sub sub]
  exact noGrid ls n cap cs ne dp dq ab ((highs a).mpr (.inl rfl)) ((highs b).mpr (.inr rfl)) highs

theorem spectrum (lin : Linear Q) (sub : S ⊆ tri Q) (crit : Critical S)
    (small : S.card ≤ 13) (cap : ∀ p, degree S p ≤ 4) (hh : (high S).card ≤ 2) :
    (low S 2).card = 0 ∧ ((high S).card = 0 ∨ (low S 1).card = 1) := by
  have point (p : Fin 13) (_ : p ∈ univ) :
      degree S p + 2*(if degree S p = 1 then 1 else 0) + (if degree S p = 2 then 1 else 0) =
      3*(if 0 < degree S p then 1 else 0) + (if 4 ≤ degree S p then 1 else 0) := by
    have := cap p
    split_ifs <;> omega
  have eq := sum_congr rfl point
  simp only [sum_add_distrib,← mul_sum,volume sub,← card_filter] at eq
  change 3*S.card + 2*(low S 1).card + (low S 2).card = 3*(used S).card + (high S).card at eq
  have a := leaves_bound lin sub crit cap hh
  have b := twos lin sub crit small cap hh
  have one : 0 < (low S 1).card → (high S).card = 2 := by
    intro pos
    obtain ⟨p,hp⟩ := card_pos.mp pos
    obtain ⟨L,sl,he,pl⟩ := pin lin sub crit cap hh p (mem_filter.mp hp).2
    rw [he,card_erase_of_mem pl,(mem_filter.mp (sub sl)).2]
  have two : 0 < (low S 2).card → 2 ≤ (high S).card := by
    intro pos
    obtain ⟨p,hp⟩ := card_pos.mp pos
    exact two_high lin sub crit (mem_filter.mp hp).2
  omega
end EFL13M33Three.Outside.Regular.Single
