module
public import EFL13.M33Three.SixCore
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q S : Family}

def used (S : Family) : Line := univ.filter (fun p => 0 < degree S p)

theorem deg_mono (sub : S ⊆ tri Q) (p : Fin 13) : degree S p ≤ degree Q p := by
  unfold degree
  rw [tri_sub sub]
  exact card_le_card (filter_subset_filter _ sub)

theorem tight_range (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122) (p : Fin 13) :
    2 ≤ degree Q p ∧ degree Q p ≤ 4 := by
  let g (p) := degree Q p * degree Q p + 12 - 7 * degree Q p
  let f (p) := degree Q p * degree Q p + 6 - 5 * degree Q p
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have calc1 : ∀ i : Fin 7, (i.val*i.val+12-7*i.val) + 7*i.val = i.val*i.val+12 ∧
      (i.val*i.val+6-5*i.val) + 5*i.val = i.val*i.val+6 := by decide +kernel
  have eq (p : Fin 13) := calc1 ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩
  have eg : ∑ p, (g p + 7 * degree Q p) = ∑ p, (degree Q p * degree Q p + 12) :=
    sum_congr rfl (fun p _ => (eq p).1)
  have ef : ∑ p, (f p + 5 * degree Q p) = ∑ p, (degree Q p * degree Q p + 6) :=
    sum_congr rfl (fun p _ => (eq p).2)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at eg ef
  unfold energy at hi
  have small (p) : g p ≤ 5 ∧ f p ≤ 5 := by
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ p)
    omega
  have calc2 : ∀ i : Fin 7, (i.val*i.val+12-7*i.val) ≤ 5 → (i.val*i.val+6-5*i.val) ≤ 5 →
      2 ≤ i.val ∧ i.val ≤ 4 ∧
      (i.val*i.val+12-7*i.val) = 2 * (if i.val = 2 then 1 else 0) ∧
      (i.val*i.val+6-5*i.val) = 2 * (if i.val = 4 then 1 else 0) := by decide +kernel
  have value (p) := calc2 ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩ (small p).1 (small p).2
  exact ⟨(value p).1,(value p).2.1⟩

theorem leaf_limit (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (sub : S ⊆ tri Q) (crit : Critical S) :
    (univ.filter (fun p => degree S p = 1)).card ≤ 1 := by
  let H := univ.filter (fun p => 4 ≤ degree S p)
  have hh : H.card ≤ 2 := by
    have le := sum_le_sum (s:=univ) (fun p _ =>
      show (if 4 ≤ degree S p then 1 else 0) ≤ degree Q p - 3 from by
        have := deg_mono sub p
        split <;> omega)
    rw [← card_filter] at le
    exact le.trans (total_excess lin t hi)
  have pin (p : Fin 13) (one : degree S p = 1) :
      ∃ T ∈ S, H = T.erase p ∧ p ∈ T := by
    obtain ⟨T,ht⟩ := card_pos.mp (show 0 < ((tri S).filter (p ∈ ·)).card from
      show 0 < degree S p by omega)
    obtain ⟨tt,pt⟩ := mem_filter.mp ht
    have st := tri_sub sub ▸ tt
    have size : (T.erase p).card = 2 := by
      rw [card_erase_of_mem pt,(mem_filter.mp (sub st)).2]
    have score := crit.large T st
    have eq := touch_score lin sub st
    rw [← add_sum_erase _ _ pt,one] at eq
    refine ⟨T,st,Eq.symm (eq_of_subset_of_card_le ?_ (by omega)),pt⟩
    intro x hx
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have le := sum_le_sum (s:=(T.erase p).erase x) (fun y _ =>
      (deg_mono sub y).trans (tight_range lin t hi y).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,size] at le
    rw [← add_sum_erase _ _ hx] at eq
    omega
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨T,st,ht,xt⟩ := pin x (mem_filter.mp hx).2
  obtain ⟨U,su,hu,yu⟩ := pin y (mem_filter.mp hy).2
  have same : T = U := by
    by_contra ne
    have inc : H ⊆ T ∩ U := subset_inter (ht.symm ▸ erase_subset x T) (hu.symm ▸ erase_subset y U)
    have le := (card_le_card inc).trans (lin T (mem_filter.mp (sub st)).1 U (mem_filter.mp (sub su)).1 ne)
    rw [ht,card_erase_of_mem xt,(mem_filter.mp (sub st)).2] at le
    omega
  subst U
  by_contra ne
  have yH : y ∈ H := ht.symm ▸ mem_erase.mpr ⟨Ne.symm ne,yu⟩
  rw [hu] at yH
  exact notMem_erase _ _ yH


theorem volume (sub : S ⊆ tri Q) :
    ∑ p : Fin 13, degree S p = 3*S.card := by
  rw [incidence,tri_sub sub]
  simp only [univ_inter]
  have three (T) (st : T ∈ S) : T.card = 3 := (mem_filter.mp (sub st)).2
  rw [sum_congr rfl three,sum_const,smul_eq_mul,mul_comm]

theorem used_size (lin : Linear Q) (t : count Q 3 = 13) (hi : energy Q ≤ 122)
    (sub : S ⊆ tri Q) (crit : Critical S) (lo : 9 ≤ S.card) (top : S.card ≤ 12) :
    (used S).card = S.card := by
  have bound := leaf_limit lin t hi sub crit
  have strict := SixCore.strict lin sub crit lo top
  have table : ∀ i : Fin 5,
      i.val * i.val + 6 * (if 0 < i.val then 1 else 0) =
      5 * i.val + 2 * (i.val - 3) + 2 * (if i.val = 1 then 1 else 0) := by decide +kernel
  have eq : ∑ p, (degree S p * degree S p + 6 * (if 0 < degree S p then 1 else 0)) =
      ∑ p, (5 * degree S p + 2 * (degree S p - 3) + 2 * (if degree S p = 1 then 1 else 0)) :=
    sum_congr rfl fun p _ => table ⟨degree S p,Nat.lt_succ_of_le ((deg_mono sub p).trans (tight_range lin t hi p).2)⟩
  have up := sum_le_sum (s:=univ) (fun p _ => Nat.sub_le_sub_right (deg_mono sub p) 3)
  have excess := up.trans (total_excess lin t hi)
  have cap := sum_le_sum (s:=univ) (fun p _ => show degree S p ≤
      3 * (if 0 < degree S p then 1 else 0) + (degree S p - 3) from by split <;> omega)
  simp only [sum_add_distrib,← mul_sum,volume sub,← card_filter] at eq cap
  unfold used
  omega

end EFL13M33Three.Outside.Regular
