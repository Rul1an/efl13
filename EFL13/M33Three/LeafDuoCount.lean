module
public import EFL13.M33Three.LeafDuoJoined
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace Duo
open EFLF3 EFL13M33Three.Outside.ShortPure Five
variable {x y z a b e p : P} {J U V : Line}

open Sharp

theorem twos (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (low : ∀ p, p ≠ x → p ≠ y → 2 ≤ degree Q p)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) :
    (weak Q).card = 2 + (centres Q).card := by
  have bal := Pad.excess top t
  rw [lossTwo xy dx dy low] at bal
  have eq (p : P) (_ : p ∈ (univ : Line)) : (1 : ℕ) =
      (if p = x then 1 else 0) + (if p = y then 1 else 0) +
      (if degree Q p = 2 then 1 else 0) +
      (if degree Q p = 3 then 1 else 0) + (if degree Q p = 4 then 1 else 0) := by
    by_cases px : p = x
    · subst p; simp [dx,xy]
    by_cases py : p = y
    · subst p; simp [dy,xy.symm]
    have := top p
    have := low p px py
    rw [ite_eq_right px,ite_eq_right py]
    split_ifs <;> omega
  have count := sum_congr (s₁:=univ) rfl eq
  have one (q : P) : ∑ p : P, (if p = q then 1 else 0 : ℕ) = 1 := by simp
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,one,one,← card_filter,← card_filter,← card_filter] at count
  change 13 * 1 = 1 + 1 + (weak Q).card + (high Q).card + (centres Q).card at count
  omega

theorem joinedTwo (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (xy : x ≠ y) (dx : degree Q x = 1) (dy : degree Q y = 1)
    (low : ∀ p, p ≠ x → p ≠ y → 2 ≤ degree Q p)
    (two : (centres Q).card = 2) (ht : U ∈ tri Q) (hx : x ∈ U) (hy : y ∈ U) :
    Colorable Q := by
  have size := twos xy dx dy low t top
  rw [two] at size
  refine joined lin sz cap xy dx dy size (fun _ m => (mem_filter.mp m).2) ?_ ht hx hy t top sep
  intro p h
  simp only [mem_insert,not_or] at h
  have := low p h.1 h.2.1
  have n : degree Q p ≠ 2 := fun e => h.2.2 (mem_filter.mpr ⟨mem_univ _,e⟩)
  omega

end Duo
end EFL13M33Three.Outside.Regular.Leaf
