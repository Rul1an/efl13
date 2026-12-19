module
public import EFL13.M33Three.ReciprocalMass
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
def remaining54 : List Shape60 :=
  [(5,4,4,7),(6,4,4,6),(5,5,4,6),(6,5,4,5),(6,6,4,4),(5,5,5,5),(6,5,5,4),(6,6,5,3),(6,6,6,2)]
theorem window18 (lin : Linear Q) (t : count Q 3 = 18) (n : ¬ narrow18 Q) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remaining54 := by
  unfold narrow18 at n
  push Not at n
  obtain ⟨T,ht,sub,x,xm,dx⟩ := n
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  have pos := upper18_iff.mp (sub (show c ∈ T by simp [e]))
  have high : 5 ≤ degree Q a := by
    simp only [e,mem_insert,mem_singleton] at xm
    rcases xm with rfl|rfl|rfl <;> omega
  have z := hits_exact lin ht
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  rw [sum3] at z
  have ca := degree_le_six lin a
  have price : count Q 3 * (60 / degree Q a + 60 / degree Q b + 60 / degree Q c) ≤ 780 := by
    have check : ∀ i j k : Fin 7, 5 ≤ i.val → 4 ≤ j.val → 4 ≤ k.val →
        18 * (60 / i.val + 60 / j.val + 60 / k.val) ≤ 780 := by decide +kernel
    rw [t]
    exact check ⟨degree Q a,by omega⟩ ⟨degree Q b,by omega⟩ ⟨degree Q c,by omega⟩ high (pos.trans lo) pos
  have h : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,by omega,ca,price,z⟩
  have key := h.classified (by omega) (by omega)
  rw [t] at key
  change _ ∈ (6,5,3,6) :: (6,6,3,5) :: remaining54 at key
  rw [List.mem_cons,List.mem_cons] at key
  refine ⟨T,a,b,c,h,?_⟩
  rcases key with k|k|k
  · simp only [Prod.mk.injEq] at k
    omega
  · simp only [Prod.mk.injEq] at k
    omega
  exact k

theorem lower18_all (lin : Linear Q) (t : count Q 3 = 18) (n : narrow18 Q) :
    ∀ x ∈ (upper18 Q)ᶜ, degree Q x = 3 := by
  have t' : (tri Q).card = 18 := t
  have upper : (∑ x ∈ upper18 Q, degree Q x) ≤ 15 + 3*(upper18 Q).card := by
    rcases upper18_size lin t n with v|v
    · have h := mass18 lin t (upper18 Q)
      rw [v] at h ⊢
      change _ ≤ 33 at h
      omega
    · have h := sum_le_sum (touchLow18 lin t n)
      rw [← incidence,sum_const,smul_eq_mul,t'] at h
      omega
  have total : ∑ x : Fin 13, degree Q x = 54 := by
    have size (T) (m : T ∈ tri Q) : T.card = 3 := (mem_filter.mp m).2
    rw [incidence]
    simp only [univ_inter]
    rw [sum_congr rfl size,sum_const,smul_eq_mul,t']
  have low (x) (m : x ∈ (upper18 Q)ᶜ) : degree Q x ≤ 3 := by
    simp only [mem_compl,upper18_iff] at m
    omega
  intro x m
  by_contra bad
  have lt := sum_lt_sum low ⟨x,m,lt_of_le_of_ne (low x m) bad⟩
  rw [sum_const,smul_eq_mul,card_compl,Fintype.card_fin] at lt
  have split := sum_add_sum_compl (upper18 Q) (degree Q)
  have := upper18_cap lin t n
  omega
end EFL13M33Three.Outside
