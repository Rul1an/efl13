module
public import EFL13.M33Three.AlmostPivot
public import EFL13.M33Three.TwoLowExtend
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family}
theorem energy121 (lin : Linear Q) (t : count Q 3 = 13)
    (lo : 121 ≤ energy Q) (hi : energy Q ≤ 122) :
    ∃ x y h k, x ≠ y ∧ degree Q x = 2 ∧ degree Q y = 2 ∧
      (∀ p, p ≠ x → p ≠ y → 3 ≤ degree Q p) ∧
      (∀ p, p ≠ h → p ≠ k → degree Q p ≤ 3) := by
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
  unfold energy at lo hi
  have small (p) : g p ≤ 5 ∧ f p ≤ 5 := by
    have := single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_univ p)
    have := single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_univ p)
    omega
  have calc2 : ∀ i : Fin 7, (i.val*i.val+12-7*i.val) ≤ 5 → (i.val*i.val+6-5*i.val) ≤ 5 →
      2 ≤ i.val ∧ i.val ≤ 4 ∧
      (i.val*i.val+12-7*i.val) = 2 * (if i.val = 2 then 1 else 0) ∧
      (i.val*i.val+6-5*i.val) = 2 * (if i.val = 4 then 1 else 0) := by decide +kernel
  have value (p) := calc2 ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩ (small p).1 (small p).2
  have l : ∑ p, g p = 2 * (univ.filter fun p => degree Q p = 2).card := by
    rw [card_filter,mul_sum]
    exact sum_congr rfl fun p _ => (value p).2.2.1
  have u : ∑ p, f p = 2 * (univ.filter fun p => degree Q p = 4).card := by
    rw [card_filter,mul_sum]
    exact sum_congr rfl fun p _ => (value p).2.2.2
  obtain ⟨x,y,ne,low⟩ := card_eq_two.mp
    (show (univ.filter fun p => degree Q p = 2).card = 2 by omega)
  obtain ⟨h,k,_,high⟩ := card_eq_two.mp
    (show (univ.filter fun p => degree Q p = 4).card = 2 by omega)
  have lx (p) : degree Q p = 2 ↔ p = x ∨ p = y := by
    have := Finset.ext_iff.mp low p
    simpa using this
  have hx (p) : degree Q p = 4 ↔ p = h ∨ p = k := by
    have := Finset.ext_iff.mp high p
    simpa using this
  refine ⟨x,y,h,k,ne,(lx _).mpr (.inl rfl),(lx _).mpr (.inr rfl),?_,?_⟩
  · intro p px py
    have two : 2 ≤ degree Q p := (value p).1
    have no : degree Q p ≠ 2 := fun e => (lx p |>.mp e).elim px py
    omega
  · intro p ph pk
    have four : degree Q p ≤ 4 := (value p).2.1
    have no : degree Q p ≠ 4 := fun e => (hx p |>.mp e).elim ph pk
    omega

theorem six_to_full (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (hi : energy Q ≤ 122) (ok : Six (tri Q)) : Colorable Q := by
  by_cases lo : 121 ≤ energy Q
  · obtain ⟨x,y,h,k,ne,dx,dy,low,top⟩ := energy121 lin t lo hi
    exact low_extend lin sz cov cap ne dx dy low h k top ok
  exact energy_colour lin sz cov cap t (by omega)
end EFL13M33Three.Outside.Regular
