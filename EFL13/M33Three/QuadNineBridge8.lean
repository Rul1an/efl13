module
public import EFL13.M33Three.QuadNineShell8
public import EFL13.M33Three.QuadNineBadge8
public import EFL13.M33Three.QuadNineBunch8
@[expose] public section
namespace EFL13M33Three.QuadNine
open Finset LL EFL13Completion
open EFL13M33Three.Vacancy (outer deg)
set_option maxHeartbeats 3600000
variable {F : Finset Line} {L M N : Line} {p : Lab} {u : Shade}
namespace Stripe3
open EFLOuter (mask mask_injective)
open EFL13Geometry (Family)
variable {D : Board} {U : Family} {roots : List ℕ} {B : Piles} {s : ℕ}

theorem certify8 (ls : Listed U roots) (ok : check roots D = true)
    (se : seals roots D = true) (idx : Table8 s roots D B)
    (checked : flow 4 4 (19-s) (trim8 s B) (full D) = true)
    (bd : s ≤ 8) (tr : ∀ M ∈ U, M.card = 3) : Bank8 s roots := by
  intro T t R h sub apart small ord tot
  unfold Listed at t
  have e : T = U := image_injective mask_injective (t.trans (show U.image mask = _ from ls).symm)
  subst T
  have ra := small 0
  have rb := small 1
  have rc : (R 3).card ≤ (R 2).card := ord (by decide : (2 : Fin 4) ≤ 3)
  have last : 7 ≤ s + (R 3).card := by have := small 2; omega
  have low (i : Fin 4) : 7 ≤ s + (R i).card :=
    last.trans (Nat.add_le_add_left (ord (show i ≤ 3 by omega)) s)
  have tags (i : Fin 4) := match8 D ls tr (h i) (small i) (low i) (sub i) idx
  choose v mem m using tags
  let f (i : Fin 4) := tag8 (R i).card (v i)
  have off (i j : Fin 4) (ne : i ≠ j) : (f i).1 &&& (f j).1 = 0 := by
    have h := (m i).apart (m j) (apart i j ne)
    exact h
  have differ (i j : Fin 4) (ne : i ≠ j) (p : i ≤ 2) : f i ≠ f j := by
    intro eq
    have le : (R 2).card ≤ (R i).card := ord p
    obtain ⟨M,q⟩ := card_pos.mp (by omega : 0 < (R i).card)
    have bit : (f i).1.testBit (mask M) = true :=
      ((m i).mem (mask M)).mpr (mem_image_of_mem _ q)
    exact clash (off i j ne) bit (eq ▸ bit)
  have inj : Function.Injective f := by
    intro i j eq
    by_contra ne
    by_cases w : i ≤ 2
    · exact differ i j ne w eq
    · exact differ j i (Ne.symm ne) (by omega) eq.symm
  let A := univ.image f
  have size : A.card = 4 := by rw [show A = univ.image f from rfl,card_image_of_injective _ inj];decide
  have dis : Apart A := by
    intro x hx y hy d
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hy
    exact off i j (fun eq => d (congrArg f eq))
  have mass : charge A = 19-s := by
    unfold charge A
    rw [sum_image inj.injOn]
    simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,← Nat.add_assoc]
    change (R 0).card + (R 1).card + (R 2).card + (R 3).card = _
    omega
  have lim : ∀ x ∈ A, x.2.1 ≤ 4 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact small i
  have incl : ∀ x ∈ A, x ∈ trim8 s B x.2.1 := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem i
  obtain ⟨k,w,common⟩ := flow_ok 4 checked (sound8 idx) size dis mass lim incl
  obtain ⟨c,works,pick⟩ := colors ls ok w
  obtain ⟨p,vac⟩ := badgeVacant ls se w pick
  refine ⟨c,p,works,?_,vac⟩
  intro i
  exact (m i).valid k c (common (f i) (mem_image_of_mem f (mem_univ i))) (fun M j => pick M (sub i j))
end Stripe3
end EFL13M33Three.QuadNine
