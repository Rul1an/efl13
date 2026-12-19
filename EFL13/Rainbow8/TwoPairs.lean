module
public import Mathlib.Data.Finset.Card
@[expose] public section
namespace EFLRainbow8
open Finset
variable {X S : Type} [DecidableEq X] [DecidableEq S] [Fintype X]

theorem two_pairs (f : X → S) (fib : ∀ s, (univ.filter fun x => f x=s).card ≤ 2)
    (A B : Finset X) (bigA : 4 ≤ A.card) (bigB : 4 ≤ B.card) :
    ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ B, ∃ d ∈ B,
      f a ≠ f b ∧ f c ≠ f d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  classical
  have lose (U : Finset X) (x : X) : U.card ≤ (U.erase x).card+1 := by
    by_cases inU : x ∈ U
    · exact (card_erase_add_one inU).symm.le
    · simp [erase_eq_of_notMem inU]
  have other (U : Finset X) (n : 3 ≤ U.card) (s : S) : ∃ x ∈ U, f x ≠ s := by
    by_contra! h
    have sub : U ⊆ univ.filter (fun x => f x = s) := fun x hx => mem_filter.mpr ⟨mem_univ _,h x hx⟩
    have := (card_le_card sub).trans (fib s); omega
  have pick (U : Finset X) (n : 3 ≤ U.card) : ∃ a ∈ U, ∃ b ∈ U, f a ≠ f b := by
    obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < U.card)
    obtain ⟨b,hb,ne⟩ := other U n (f a)
    exact ⟨a,ha,b,hb,ne.symm⟩
  have finish (a b) (ha : a ∈ A) (hb : b ∈ A) (ne : f a ≠ f b)
      (room : 3 ≤ ((B.erase a).erase b).card) : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ B, ∃ d ∈ B,
        f a ≠ f b ∧ f c ≠ f d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    obtain ⟨c,hc,d,hd,cd⟩ := pick _ room
    obtain ⟨cb,ca,cm⟩ := mem_erase.mp hc |>.imp_right mem_erase.mp
    obtain ⟨db,da,dm⟩ := mem_erase.mp hd |>.imp_right mem_erase.mp
    exact ⟨a,ha,b,hb,c,cm,d,dm,ne,cd,ca.symm,da.symm,cb.symm,db.symm⟩
  by_cases large : 5 ≤ B.card
  · obtain ⟨a,ha,b,hb,ne⟩ := pick A (by omega)
    apply finish a b ha hb ne
    have h := lose B a
    have j := lose (B.erase a) b
    omega
  by_cases outside : ∃ a ∈ A, a ∉ B
  · obtain ⟨a,ha,no⟩ := outside
    obtain ⟨b,hb,ne⟩ := other A (by omega) (f a)
    apply finish a b ha hb ne.symm
    rw [erase_eq_of_notMem no]
    have := lose B b
    omega
  have subset : A ⊆ B := fun x h => by_contra (fun bad => outside ⟨x,h,bad⟩)
  have equal := eq_of_subset_of_card_le subset (by omega)
  subst B
  obtain ⟨a,ha,b,hb,ab⟩ := pick A (by omega)
  have size : 2 ≤ ((A.erase a).erase b).card := by
    have := lose A a
    have := lose (A.erase a) b
    omega
  obtain ⟨c,hc,d,hd,cd⟩ := one_lt_card.mp size
  obtain ⟨cb,ca,cm⟩ := mem_erase.mp hc |>.imp_right mem_erase.mp
  obtain ⟨db,da,dm⟩ := mem_erase.mp hd |>.imp_right mem_erase.mp
  by_cases diff : f c ≠ f d
  · exact ⟨a,ha,b,hb,c,cm,d,dm,ab,diff,ca.symm,da.symm,cb.symm,db.symm⟩
  have same := not_ne_iff.mp diff
  have impossible (z) (zc : z ≠ c) (zd : z ≠ d) : f z ≠ f c := by
    intro eq
    have sub : ({z,c,d} : Finset X) ⊆ univ.filter (fun x => f x = f c) := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simp [eq,same]
    have bound := (card_le_card sub).trans (fib _)
    simp [zc,zd,cd] at bound
  exact ⟨a,ha,c,cm,b,hb,d,dm,impossible a ca.symm da.symm,(impossible b cb.symm db.symm).trans_eq same,
    fun eq => ab (eq ▸ rfl),da.symm,cb,cd⟩
end EFLRainbow8
