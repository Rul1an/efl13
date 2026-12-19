module
public import EFL13.M33Three.ReciprocalLow
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
theorem mass18 (lin : Linear Q) (t : count Q 3 = 18) (H : Line) :
    (∑ x ∈ H, degree Q x) + ((tri Q).filter (fun T => Disjoint H T)).card ≤
      18 + H.card.choose 2 := by
  have check : ∀ i : Fin 4, i.val + (if i.val = 0 then 1 else 0) ≤
      1 + i.val.choose 2 := by decide +kernel
  have le (T) (m : T ∈ tri Q) :
      (H ∩ T).card + (if Disjoint H T then 1 else 0) ≤ 1 + (H ∩ T).card.choose 2 := by
    have z := (card_le_card (inter_subset_right : H ∩ T ⊆ T)).trans_eq (mem_filter.mp m).2
    simpa only [card_eq_zero,← disjoint_iff_inter_eq_empty] using
      check ⟨_,Nat.lt_succ_of_le z⟩
  have cap := sum_le_sum le
  rw [incidence,card_filter]
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at cap
  change (tri Q).card = 18 at t
  have := pairBudget lin H
  omega

theorem upper18_size (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q) :
    (upper18 Q).card = 6 ∨ (upper18 Q).card = 7 := by
  have hi := upper18_cap lin t n
  have lo := upper18_mass t
  have b := mass18 lin t (upper18 Q)
  have six := sum_le_sum (s := upper18 Q) (f := degree Q) (g := fun _ => 6)
    (fun p _ => degree_le_six lin p)
  rw [sum_const,smul_eq_mul] at six
  by_contra bad
  have eq : (upper18 Q).card = 5 := by omega
  rw [eq] at b
  change _ ≤ 28 at b
  omega

theorem touchLow18 (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q)
    (T) (m : T ∈ tri Q) : (upper18 Q ∩ T).card ≤ 2 := by
  have three := (mem_filter.mp m).2
  by_contra! h
  have sub : T ⊆ upper18 Q :=
    inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right (by omega))
  have small := sum_le_sum (n T m sub)
  rw [sum_const,smul_eq_mul,three] at small
  have b := mass18 lin t (upper18 Q \ T)
  have pos : 0 < ((tri Q).filter (fun U => Disjoint (upper18 Q \ T) U)).card :=
    card_pos.mpr ⟨T,mem_filter.mpr ⟨m,disjoint_sdiff_self_left⟩⟩
  have eq := sum_sdiff (f := degree Q) sub
  have lo := upper18_mass t
  rw [card_sdiff_of_subset sub,three] at b
  rcases upper18_size lin t n with v|v
  · rw [v] at b
    change _ ≤ 21 at b
    omega
  · rw [v] at b
    change _ ≤ 24 at b
    omega

theorem pattern18 (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q) :
    ((upper18 Q).card = 7 ∧ ∀ T ∈ tri Q, (upper18 Q ∩ T).card = 2) ∨
    ((upper18 Q).card = 6 ∧ (∀ T ∈ tri Q, (upper18 Q ∩ T).card ∈ ({1,2} : Finset ℕ)) ∧
        ((tri Q).filter (fun T => (upper18 Q ∩ T).card = 2)).card = 15) := by
  have hi := touchLow18 lin t n
  have lo := upper18_mass t
  rw [incidence] at lo
  have total : (tri Q).card = 18 := t
  rcases upper18_size lin t n with v|v
  · right
    have cap := mass18 lin t (upper18 Q)
    rw [incidence] at cap
    rw [v] at cap
    change _ ≤ 33 at cap
    have pos (T) (m : T ∈ tri Q) : (upper18 Q ∩ T).card ≠ 0 := by
      intro zero
      have dis := disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)
      have := card_pos.mpr (show ((tri Q).filter (fun U => Disjoint (upper18 Q) U)).Nonempty
        from ⟨T,mem_filter.mpr ⟨m,dis⟩⟩)
      omega
    refine ⟨v,?_,?_⟩
    · intro T m
      have := hi T m
      have := pos T m
      simp only [mem_insert,mem_singleton]
      omega
    have each (T) (m : T ∈ tri Q) : (upper18 Q ∩ T).card =
        1 + if (upper18 Q ∩ T).card = 2 then 1 else 0 := by
      have := hi T m
      have := pos T m
      split <;> omega
    have eq := sum_congr (rfl : tri Q = tri Q) each
    rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at eq
    omega
  · left
    refine ⟨v,fun T m => ?_⟩
    by_contra bad
    have lt := sum_lt_sum hi ⟨T,m,lt_of_le_of_ne (hi T m) bad⟩
    rw [sum_const,smul_eq_mul] at lt
    omega
end EFL13M33Three.Outside
