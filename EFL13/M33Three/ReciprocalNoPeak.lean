module
public import EFL13.M33Three.ReciprocalStarPrice
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
theorem notAllSix (lin : Linear Q) (t : count Q 3 = 19) :
    ∃ T ∈ tri Q, charged19 Q T ≤ 41 ∧ ¬ T ⊆ sixSet Q := by
  obtain ⟨T,ht,tiny⟩ := small19 lin t
  by_contra! none
  have full : T ⊆ sixSet Q := none T ht tiny
  have size := sixLimit lin t.le
  let G := fun U => (sixSet Q ∩ U).card.choose 2
  have g : G T = 3 := by
    unfold G
    rw [inter_eq_right.mpr full,(mem_filter.mp ht).2]
    decide
  have raw : weight60 Q T = 30 := by
    have same (x) (m : x ∈ T) : 60 / degree Q x = 10 := by
      rw [(mem_filter.mp (full m)).2]
    unfold weight60
    rw [sum_congr rfl same,sum_const,smul_eq_mul,(mem_filter.mp ht).2]
  have gt : charged19 Q T = 36 := by
    change weight60 Q T + 2 * G T = 36
    omega
  have expensive (U) (m : U ∈ tri Q) (ne : U ≠ T) : 42 ≤ charged19 Q U := by
    by_contra! h
    have low := none U m (by omega)
    have over := card_le_card (union_subset low full)
    have small := lin U (mem_filter.mp m).1 T (mem_filter.mp ht).1 ne
    have eq := card_union_add_card_inter U T
    rw [(mem_filter.mp m).2,(mem_filter.mp ht).2] at eq
    omega
  have total : (∑ U ∈ tri Q, charged19 Q U) ≤ 780 + 2 * (sixSet Q).card.choose 2 := by
    unfold charged19
    rw [sum_add_distrib,← mul_sum]
    exact Nat.add_le_add (total60 Q) (Nat.mul_le_mul_left _ (pairBudget lin _))
  have four : (sixSet Q).card = 4 := by
    by_contra h
    have lt : ∀ i : Fin 4, i.val.choose 2 ≤ 3 := by decide +kernel
    have cap : (sixSet Q).card.choose 2 ≤ 3 := lt ⟨(sixSet Q).card, Nat.lt_of_le_of_ne size h⟩
    have bound := sum_le_sum (s := (tri Q).erase T) (f := fun _ => 42)
      (g := charged19 Q) (fun U m => expensive U (mem_erase.mp m).2 (mem_erase.mp m).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem ht] at bound
    have := sum_erase_add (tri Q) (charged19 Q) ht
    change (tri Q).card = 19 at t
    omega
  rw [four] at total
  change _ ≤ 792 at total
  obtain ⟨a,ma⟩ := card_pos.mp (show 0 < T.card by rw [(mem_filter.mp ht).2];decide)
  obtain ⟨b,mb,nb⟩ := exists_mem_notMem_of_card_lt_card
    (show T.card < (sixSet Q).card by rw [four,(mem_filter.mp ht).2];decide)
  have da : degree Q a = 6 := (mem_filter.mp (full ma)).2
  have db : degree Q b = 6 := (mem_filter.mp mb).2
  let A := (tri Q).filter (a ∈ ·)
  let B := (tri Q).filter (b ∈ ·)
  have ta : T ∈ A := mem_filter.mpr ⟨ht,ma⟩
  have other := sum_le_sum (s := tri Q \ A) (f := fun _ => 42) (g := charged19 Q)
    (fun U m => expensive U (mem_sdiff.mp m).1 (by rintro rfl;exact (mem_sdiff.mp m).2 ta))
  have sa : A ⊆ tri Q := filter_subset _ _
  have split := sum_sdiff (f := charged19 Q) sa
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset sa] at other
  change (tri Q).card = 19 at t
  have eq (S : Family) : (∑ U ∈ S, charged19 Q U) =
      (∑ U ∈ S, weight60 Q U) + 2 * ∑ U ∈ S, G U := by
    unfold charged19 G
    rw [sum_add_distrib,← mul_sum]
  have hi : 3 ≤ ∑ U ∈ A, G U := g ▸ single_le_sum (f := G) (fun _ _ => Nat.zero_le _) ta
  have sb : B ⊆ (tri Q).erase T := by
    intro U m
    obtain ⟨p,q⟩ := mem_filter.mp m
    exact mem_erase.mpr ⟨by rintro rfl;exact nb q,p⟩
  have lo : (∑ U ∈ B, G U) ≤ 3 := by
    have e := sum_le_sum_of_subset_of_nonneg sb (f := G) (fun _ _ _ => Nat.zero_le _)
    have c : (∑ U ∈ tri Q, G U) ≤ 6 := by
      have z := pairBudget lin (sixSet Q)
      rw [four] at z
      exact z
    have := sum_erase_add (tri Q) G ht
    omega
  have bottom := sum_le_sum (s := B) (f := fun _ => 42) (g := charged19 Q)
    (fun U m => expensive U (mem_erase.mp (sb m)).2 (mem_erase.mp (sb m)).1)
  have same : (∑ U ∈ A, weight60 Q U) = ∑ U ∈ B, weight60 Q U :=
    (starPrice lin a da).trans (starPrice lin b db).symm
  rw [sum_const,smul_eq_mul,eq B] at bottom
  rw [eq A] at split
  change A.card = 6 at da
  change B.card = 6 at db
  omega
end EFL13M33Three.Outside
