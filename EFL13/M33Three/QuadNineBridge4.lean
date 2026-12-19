module
public import EFL13.M33Three.QuadNineScan4
public import EFL13.M33Three.QuadNineShell4
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective)
open EFL13Geometry (Family)
variable {D : Board} {U : Family} {roots : List ℕ} {rs ss : List Ticket} {b cut : ℕ}

theorem certify4 (ls : Listed U roots) (ok : check roots D = true)
    (index : tickets roots D = rs) (short : shorts roots D = ss)
    (checked : pass4 b cut rs ss D = true)
    (hb : b ≤ 3) (cost : deg U 0 = b+1) (tr : ∀ M ∈ U, M.card = 3) : Bank4 roots := by
  intro T t R h n sub apart bound
  unfold Listed at t
  have e : T = U := image_injective mask_injective (t.trans (show U.image mask = _ from ls).symm)
  subst T
  have tags (i : Fin 4) : ∃ v, (if i = 3 then v ∈ ss else v ∈ rs) ∧ Matches D (R i) v := by
    have size := n i
    by_cases hz : i = 3
    · simp only [hz,↓reduceIte] at size ⊢
      rw [← short]
      exact match_short D ls tr (h 3) size (sub 3)
    · simp only [hz,↓reduceIte] at size ⊢
      rw [← index]
      exact match_ticket D ls tr (h i) size (sub i)
  choose f mem m using tags
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    obtain ⟨M,q⟩ := card_pos.mp (by rw [n i];split <;> decide : 0 < (R i).card)
    have bit := ((m i).mem (mask M)).mpr (mem_image_of_mem _ q)
    exact clash ((m i).apart (m j) (apart i j ne)) bit (eq ▸ bit)
  let A := (univ.erase (3 : Fin 4)).image f
  have size : A.card = 3 := by
    unfold A
    rw [card_image_of_injective _ inj]
    decide
  have dis : Apart A := by
    intro x hx y hy d
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact (m i).apart (m j) (apart i j (fun eq => d (congrArg f eq)))
  have cap : charge A + (f 3).2.1 ≤ b := by
    unfold charge A
    rw [sum_image inj.injOn,add_comm,add_sum_erase univ (fun i => (f i).2.1) (mem_univ (3 : Fin 4))]
    simp only [fun i => (m i).cost,← sum_filter,sum_const,smul_eq_mul,mul_one]
    rw [cost] at bound
    exact Nat.le_of_lt_succ bound
  have incl (v : Ticket) (i : v ∈ A) : v ∈ rs := by
    obtain ⟨j,u,rfl⟩ := mem_image.mp i
    simpa only [(mem_erase.mp u).1,↓reduceIte] using mem j
  have off (v : Ticket) (i : v ∈ A) : (f 3).1 &&& v.1 = 0 := by
    obtain ⟨j,u,rfl⟩ := mem_image.mp i
    exact (m 3).apart (m j) (apart 3 j (mem_erase.mp u).1.symm)
  have last : f 3 ∈ ss := by simpa using mem 3
  obtain ⟨k,w,common⟩ := pass4_ok hb checked size dis incl last off cap
  rw [Nat.testBit_and,Bool.and_eq_true] at w
  obtain ⟨c,works,pick⟩ := colors ls ok w.1
  refine ⟨c,works,?_⟩
  intro i
  have litRow : (f i).2.2.testBit k = true := by
    by_cases z : i = 3
    · exact z.symm ▸ w.2
    exact common _ (mem_image_of_mem _ (mem_erase.mpr ⟨z,mem_univ i⟩))
  exact (m i).valid k c litRow (fun M j => pick M (sub i j))
end Stripe3
end EFL13M33Three.QuadNine
