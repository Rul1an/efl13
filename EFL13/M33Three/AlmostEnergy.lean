module
public import EFL13.M33Three.AlmostColour
@[expose] public section
namespace EFL13M33Three.Outside.Regular
open EFL13Geometry EFL13Completion Finset
variable {Q : Family}
def energy (Q : Family) := ∑ p : Fin 13, degree Q p * degree Q p

theorem single (f : Fin 13 → ℕ) (b : ∑ p, f p ≤ 1) (x : Fin 13) (pos : 0 < f x) :
    f x = 1 ∧ ∀ y, y ≠ x → f y = 0 := by
  rw [← add_sum_erase _ _ (mem_univ x)] at b
  refine ⟨by omega,fun y ne => ?_⟩
  have le : f y ≤ ∑ z ∈ univ.erase x, f z :=
    single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,mem_univ y⟩)
  omega

theorem light (lin : Linear Q) (t : count Q 3 = 13) (lim : energy Q ≤ 120)
    (link : SkewLink Q 3) : ∃ x h, Almost Q x h := by
  have total : ∑ p : Fin 13, degree Q p = 39 := by
    rw [incidence]
    simp only [univ_inter]
    have three (T : Line) (ht : T ∈ tri Q) : T.card = 3 := (mem_filter.mp ht).2
    change (tri Q).card = 13 at t
    rw [sum_congr rfl three,sum_const,smul_eq_mul,t]
  have estimate : ∀ i : Fin 7, 7*i.val + 2*(3-i.val) ≤ i.val*i.val + 12 ∧
      5*i.val + 2*(i.val-3) ≤ i.val*i.val + 6 := by decide +kernel
  have point (p : Fin 13) := estimate ⟨degree Q p,Nat.lt_succ_of_le (degree_le_six lin p)⟩
  have low := sum_le_sum (s:=univ) (fun p _ => (point p).1)
  have high := sum_le_sum (s:=univ) (fun p _ => (point p).2)
  simp only [sum_add_distrib,← mul_sum,total,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at low high
  unfold energy at lim
  obtain ⟨_,_,h,_,_,_,_,hh,_⟩ := link
  obtain ⟨x,hx⟩ : ∃ x, degree Q x < 3 := by
    by_contra! no
    have le : (∑ _p : Fin 13, 3) < ∑ p : Fin 13, degree Q p :=
      sum_lt_sum (fun p _ => no p) ⟨h,mem_univ _,hh⟩
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,total] at le
    omega
  obtain ⟨lx,restL⟩ := single (fun p => 3 - degree Q p) (by omega) x (by omega)
  obtain ⟨uh,restH⟩ := single (fun p => degree Q p - 3) (by omega) h (by omega)
  refine ⟨x,h,⟨by omega,by omega,?_⟩⟩
  intro p px ph
  have := restL p px
  have := restH p ph
  omega

theorem energy_colour (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (lim : energy Q ≤ 120) : Colorable Q := by
  apply reduce lin sz cap t
  intro link
  obtain ⟨x,h,a⟩ := light lin t lim link
  exact almost_colour lin sz cov cap a

theorem reduce_heavy (lin : Linear Q) (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cov : Covers Q) (cap : ∀ L ∈ Q, L.card ≤ 3) (t : count Q 3 = 13)
    (solve : SkewLink Q 3 → 121 ≤ energy Q → Colorable Q) : Colorable Q := by
  apply reduce lin sz cap t
  intro link
  by_cases lim : energy Q ≤ 120
  · exact energy_colour lin sz cov cap t lim
  exact solve link (by omega)
end EFL13M33Three.Outside.Regular
