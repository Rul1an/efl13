module
public import EFL13.M33Three.FlatCutSix
@[expose] public section
namespace EFL13M33Three.Outside.Regular.FlatCut
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

theorem number (top : ∀ p, degree Q p ≤ 4) : high Q = low Q 4 := by
  ext p
  have := top p
  simp only [high,low,mem_filter,mem_univ,true_and]
  omega

theorem four (t : count Q 3 = 13) (top : ∀ p, degree Q p ≤ 4)
    (many : (high Q).card = 4) (few : (low Q 1).card ≤ 1) :
    ∃ T ∈ tri Q, 2 ≤ (high Q ∩ T).card ∧ (low Q 1 ∩ T).card = 0 := by
  by_contra! no
  have step (T) (ht : T ∈ tri Q) :
      (high Q ∩ T).card ≤ 1 + (low Q 1 ∩ T).card := by
    by_cases two : 2 ≤ (high Q ∩ T).card
    · have h := no T ht two
      obtain ⟨p,hp⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      obtain ⟨lp,pt⟩ := mem_inter.mp hp
      have sub : high Q ∩ T ⊆ T.erase p := by
        intro q hq
        obtain ⟨hi,qt⟩ := mem_inter.mp hq
        have := (mem_filter.mp hi).2
        have := (mem_filter.mp lp).2
        exact mem_erase.mpr ⟨by grind,qt⟩
      have le := card_le_card sub
      rw [card_erase_of_mem pt,(mem_filter.mp ht).2] at le
      omega
    omega
  have h := sum_le_sum step
  have big (p) (hp : p ∈ high Q) : degree Q p = 4 := le_antisymm (top p) (mem_filter.mp hp).2
  have one (p) (hp : p ∈ low Q 1) : degree Q p = 1 := (mem_filter.mp hp).2
  change (tri Q).card = 13 at t
  rw [← incidence,sum_congr rfl big,sum_const,smul_eq_mul,many,sum_add_distrib,
      sum_const,smul_eq_mul,t,← incidence,sum_congr rfl one,sum_const,smul_eq_mul] at h
  omega

theorem three (top : ∀ p, degree Q p ≤ 4)
    (many : (high Q).card = 3) (few : (low Q 1).card = 1) (two : (low Q 2).card = 1)
    (pos : ∀ p, 0 < degree Q p) :
    ∃ T ∈ tri Q, 1 ≤ (high Q ∩ T).card ∧ Clean Q T := by
  by_contra! no
  have step (T) (ht : T ∈ tri Q) :
      (high Q ∩ T).card ≤ 3 * ((low Q 1 ∩ T).card + (low Q 2 ∩ T).card) := by
    have le := (card_le_card (inter_subset_left (s₁:=high Q) (s₂:=T))).trans many.le
    by_cases large : 1 ≤ (high Q ∩ T).card
    · have bad : ¬ Clean Q T := no T ht large
      unfold Clean at bad
      push Not at bad
      obtain ⟨p,pt,lt⟩ := bad
      have := pos p
      rcases (show degree Q p = 1 ∨ degree Q p = 2 by omega) with v|v
      · have : 0 < (low Q 1 ∩ T).card := card_pos.mpr
          ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,pt⟩⟩
        omega
      have : 0 < (low Q 2 ∩ T).card := card_pos.mpr
        ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,v⟩,pt⟩⟩
      omega
    omega
  have h := sum_le_sum step
  have big (p) (hp : p ∈ high Q) : degree Q p = 4 := le_antisymm (top p) (mem_filter.mp hp).2
  have small (n) (p) (hp : p ∈ low Q n) : degree Q p = n := (mem_filter.mp hp).2
  rw [← incidence,sum_congr rfl big,sum_const,smul_eq_mul,many,← mul_sum,sum_add_distrib,
      ← incidence,← incidence,sum_congr rfl (small 1),sum_congr rfl (small 2),
      sum_const,sum_const,smul_eq_mul,smul_eq_mul] at h
  omega
end EFL13M33Three.Outside.Regular.FlatCut
