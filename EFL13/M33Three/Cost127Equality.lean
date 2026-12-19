module
public import EFL13.M33Three.Cost127Price
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost127
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T A B : Line} {x y h : Fin 13}

set_option linter.unusedSimpArgs false in
theorem price_le (d : Data Q) (T) (ht : T ∈ tri Q) : price Q T ≤ limit Q T := by
  have p := profile d ht
  have s := d.flat T ht
  have n : (normal Q ∩ T).card ≤ 3 := (card_le_card inter_subset_left).trans d.sizes.2.1.le
  unfold price limit
  have cases : (normal Q ∩ T).card = 0 ∨ (normal Q ∩ T).card = 1 ∨
      (normal Q ∩ T).card = 2 ∨ (normal Q ∩ T).card = 3 := by omega
  have n0 : Nat.choose 0 2 = 0 := rfl
  have n1 : Nat.choose 1 2 = 0 := rfl
  have n2 : Nat.choose 2 2 = 1 := rfl
  have n3 : Nat.choose 3 2 = 3 := rfl
  rcases cases with v|v|v|v <;> simp only [v,n0,n1,n2,n3] <;> omega

theorem attained (d : Data Q) (ht : T ∈ tri Q) : price Q T = limit Q T := by
  have energy127 : energy Q = 127 := by
    have h := d.histogram
    simp only [hist,Prod.mk.injEq] at h
    have := (distribution d.top d.count13).2.2
    omega
  unfold energy at energy127
  have bound := quota d.lin (normal Q)
  rw [d.sizes.2.1] at bound
  have pt (p) (hp : p ∈ normal Q) : degree Q p = 3 := (mem_filter.mp hp).2
  have ct : (tri Q).card = 13 := d.count13
  by_contra no
  have lt := sum_lt_sum (s:=tri Q) (price_le d) ⟨T,ht,lt_of_le_of_ne (price_le d _ ht) no⟩
  unfold price limit at lt
  rw [sum_add_distrib,all_scores,← incidence,sum_congr rfl pt,sum_const,smul_eq_mul,d.sizes.2.1,
    sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,ct,energy127] at lt
  rw [show Nat.choose 3 2 = 3 from rfl] at bound
  omega

set_option linter.unusedSimpArgs false in
theorem classify (d : Data Q) (ht : T ∈ tri Q) :
    ((normal Q ∩ T).card = 2 ∧ (low Q 4 ∩ T).card = 1) ∨
    ((normal Q ∩ T).card = 1 ∧ (low Q 4 ∩ T).card = 1) ∨
    ((normal Q ∩ T).card = 0 ∧ (low Q 4 ∩ T).card = 2) := by
  have eq := attained d ht
  have p := profile d ht
  have s := d.flat T ht
  have n : (normal Q ∩ T).card ≤ 3 := (card_le_card inter_subset_left).trans d.sizes.2.1.le
  unfold price limit at eq
  have cases : (normal Q ∩ T).card = 0 ∨ (normal Q ∩ T).card = 1 ∨
      (normal Q ∩ T).card = 2 ∨ (normal Q ∩ T).card = 3 := by omega
  have n0 : Nat.choose 0 2 = 0 := rfl
  have n1 : Nat.choose 1 2 = 0 := rfl
  have n2 : Nat.choose 2 2 = 1 := rfl
  have n3 : Nat.choose 3 2 = 3 := rfl
  rcases cases with v|v|v|v <;> simp only [v,n0,n1,n2,n3] at eq <;> omega
end EFL13M33Three.Outside.Regular.Cost127
