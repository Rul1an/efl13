module
public import EFL13.M33Three.ReciprocalPairBudget
public import EFL13.M33Three.ReciprocalList
@[expose] public section
namespace EFL13M33Three.Outside
open EFL13Geometry Finset
variable {Q : Family}
set_option maxHeartbeats 4800000
def charged19 (Q : Family) (T : Line) :=
  weight60 Q T + 2 * (sixSet Q ∩ T).card.choose 2

theorem small19 (lin : Linear Q) (t : count Q 3 = 19) :
    ∃ T ∈ tri Q, charged19 Q T ≤ 41 := by
  have b := pairBudget lin (sixSet Q)
  have size := sixLimit lin t.le
  have lt : ∀ i : Fin 5, i.val.choose 2 ≤ 6 := by decide +kernel
  have pairs := b.trans (lt ⟨_,Nat.lt_succ_of_le size⟩)
  have sum : ∑ T ∈ tri Q, charged19 Q T ≤ 792 := by
    unfold charged19
    rw [sum_add_distrib,← mul_sum]
    have := total60 Q
    omega
  by_contra! h
  have bound := sum_le_sum (s := tri Q) (f := fun _ => 42) (g := charged19 Q)
    (fun T m => h T m)
  rw [sum_const,smul_eq_mul] at bound
  change (tri Q).card = 19 at t
  omega

def remaining57 : List Shape60 :=
  [(6,4,4,7),(5,5,4,7),(6,5,4,6),(6,6,4,5),(5,5,5,6),(6,5,5,5),(6,6,5,4),(6,6,6,3)]
theorem window19 (lin : Linear Q) (t : count Q 3 = 19) :
    ∃ T a b c, Centre60 Q T a b c ∧
      (degree Q a,degree Q b,degree Q c,(away Q T).card) ∈ remaining57 := by
  obtain ⟨T,ht,tiny⟩ := small19 lin t
  obtain ⟨a,b,c,ab,ac,bc,e,lo,hi⟩ := ordered60 ht
  have pos : 0 < degree Q c := card_pos.mpr ⟨T,mem_filter.mpr ⟨ht,by simp [e]⟩⟩
  have z := hits_exact lin ht
  have sum3 (f : Fin 13 → ℕ) : (∑ x ∈ T, f x) = f a + f b + f c := by
    simp [e,ab,ac,bc,Nat.add_assoc]
  unfold charged19 weight60 at tiny
  rw [sum3] at tiny z
  have h : Centre60 Q T a b c :=
    ⟨ht,ab,ac,bc,e,⟨lo,hi⟩,pos,degree_le_six lin a,by rw [t];omega,z⟩
  refine ⟨T,a,b,c,h,?_⟩
  have key := h.classified (by omega) (by omega)
  rw [t] at key
  change _ ∈ (6,6,3,6) :: remaining57 at key
  apply (List.mem_cons.mp key).resolve_left
  intro bad
  simp only [Prod.mk.injEq] at bad
  obtain ⟨i,j,k,_⟩ := bad
  have eq : sixSet Q ∩ T = {a,b} := by
    ext x
    simp only [sixSet,e,mem_inter,mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨v,rfl|rfl|rfl⟩ <;> first | simp | omega
    · rintro (rfl|rfl) <;> simp [i,j]
  rw [i,j,k,eq,card_pair ab] at tiny
  exact (by decide : ¬ (60/6 + 60/6 + 60/3 + 2 * Nat.choose 2 2 ≤ 41)) tiny
end EFL13M33Three.Outside
