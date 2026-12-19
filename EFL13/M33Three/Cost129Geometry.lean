module
public import EFL13.M33Three.ZeroFive
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Cost129
open EFL13Geometry EFL13Completion EFLFan Finset Single Reserve
variable {Q : Family} {T : Line}

structure Data (Q : Family) : Prop where
  lin : Linear Q
  count13 : count Q 3 = 13
  flat : Flat Q
  top : ∀ p, degree Q p ≤ 4
  histogram : hist Q = (0,1,3,4,5)

def value (Q : Family) (T : Line) := (∑ p ∈ T, degree Q p) + (low Q 1 ∩ T).card

theorem upper (d : Data Q) (T) (ht : T ∈ tri Q) : value Q T ≤ 10 := by
  have s := d.flat T ht
  obtain ⟨p,q,r,pq,pr,qr,eq⟩ := card_eq_three.mp (mem_filter.mp ht).2
  have cn : (low Q 1 ∩ T).card = ∑ x ∈ T, if degree Q x = 1 then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext; simp [low]; tauto
  rw [value,cn]
  have dp := d.top p
  have dq := d.top q
  have dr := d.top r
  simp only [eq,sum_insert (show p ∉ ({q,r} : Line) by simp [pq,pr]),
    sum_insert (show q ∉ ({r} : Line) by simp [qr]),sum_singleton] at s ⊢
  split_ifs <;> omega

theorem exact_value (d : Data Q) (ht : T ∈ tri Q) : value Q T = 10 := by
  have h := d.histogram
  simp only [hist,Prod.mk.injEq] at h
  have sq := (distribution d.top d.count13).2.2
  by_contra no
  have lt := sum_lt_sum (s:=tri Q) (f:=value Q) (g:=fun _ => 10)
    (upper d) ⟨T,ht,lt_of_le_of_ne (upper d _ ht) no⟩
  have point (p) (hp : p ∈ low Q 1) : degree Q p = 1 := (mem_filter.mp hp).2
  have n : (tri Q).card = 13 := d.count13
  unfold value at lt
  rw [sum_add_distrib,all_scores,← incidence,sum_congr rfl point,
    sum_const,sum_const,smul_eq_mul,smul_eq_mul,n] at lt
  unfold energy at sq
  omega

theorem classify (d : Data Q) (T) (ht : T ∈ tri Q) :
    ((normal Q ∩ T).card = 2 ∧ (low Q 4 ∩ T).card = 1) ∨
    ((normal Q ∩ T).card = 0 ∧ (low Q 4 ∩ T).card = 2) := by
  have tally (v) : (low Q v ∩ T).card = ∑ x ∈ T, if degree Q x = v then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext; simp [low]; tauto
  have pt (p) (hp : p ∈ T) : degree Q p + (if degree Q p = 1 then 1 else 0) =
      2 + (if degree Q p = 3 then 1 else 0) + (if degree Q p = 4 then 1 else 0) * 2 := by
    have := d.top p
    have : 0 < degree Q p := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,hp⟩⟩
    split_ifs <;> omega
  have eq := sum_congr rfl pt
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,
    (mem_filter.mp ht).2,← sum_mul,← tally 1,← tally 3,← tally 4] at eq
  have total := exact_value d ht
  unfold value at total
  have le : (low Q 3 ∩ T).card ≤ 3 := (card_le_card inter_subset_right).trans (mem_filter.mp ht).2.le
  change ((low Q 3 ∩ T).card = 2 ∧ _) ∨ ((low Q 3 ∩ T).card = 0 ∧ _)
  omega

theorem ordinary_six (d : Data Q) :
    ((tri Q).filter fun T => (normal Q ∩ T).card = 2).card = 6 := by
  have pt (T) (ht : T ∈ tri Q) :
      (normal Q ∩ T).card = (if (normal Q ∩ T).card = 2 then 1 else 0) * 2 := by
    rcases classify d T ht with a|a <;> simp [a.1]
  have eq := sum_congr rfl pt
  have three (p) (hp : p ∈ normal Q) : degree Q p = 3 := (mem_filter.mp hp).2
  have h := d.histogram
  simp only [hist,Prod.mk.injEq] at h
  have n : (normal Q).card = 4 := h.2.2.2.1
  rw [← incidence,sum_congr rfl three,sum_const,smul_eq_mul,n,← sum_mul,← card_filter] at eq
  omega
end EFL13M33Three.Outside.Regular.Cost129
