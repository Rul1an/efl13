module
public import EFL13.M33Three.LeafMatchPlane
@[expose] public section
namespace EFL13M33Three.Outside.Regular.Leaf
open EFL13Geometry EFL13Completion EFLFan Finset Walk
variable {Q H R : Family} {L A : Line} {c : Line → C} {i : C}
namespace DoubleStar
open EFLF3 EFL13M33Three.Outside.ShortPure Sharp
variable {x y z p : P} {U V W T D : Line} {B S : Family} {f : Line → Line}

def Census (Q : Family) (z l w h c : ℕ) :=
  number Q 0 = z ∧ number Q 1 = l ∧ number Q 2 = w ∧ number Q 3 = h ∧ number Q 4 = c

def Ten (Q : Family) :=
  Census Q 0 3 1 8 1 ∨
  Census Q 1 1 2 8 1 ∨
  Census Q 1 2 0 9 1 ∨
  Census Q 2 0 1 9 1 ∨
  Census Q 0 3 2 6 2 ∨
  Census Q 0 4 0 7 2 ∨
  Census Q 1 1 3 6 2 ∨
  Census Q 1 2 1 7 2 ∨
  Census Q 2 0 2 7 2 ∨
  Census Q 2 1 0 8 2

theorem countAll (top : ∀ p, degree Q p ≤ 4) :
    number Q 0 + number Q 1 + number Q 2 + number Q 3 + number Q 4 = 13 ∧
    loss Q = 2 * number Q 0 + number Q 1 := by
  have eq (p : P) (_ : p ∈ (univ : Line)) : (1 : ℕ) =
      (if degree Q p = 0 then 1 else 0) + (if degree Q p = 1 then 1 else 0) +
      (if degree Q p = 2 then 1 else 0) + (if degree Q p = 3 then 1 else 0) +
      (if degree Q p = 4 then 1 else 0) := by
    have := top p
    split_ifs <;> omega
  have count := sum_congr (s₁:=univ) rfl eq
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,sum_add_distrib,sum_add_distrib,
      sum_add_distrib,sum_add_distrib,← card_filter,← card_filter,← card_filter,← card_filter,
      ← card_filter] at count
  have ld (p : P) (_ : p ∈ (univ : Line)) : 2 - degree Q p =
      2 * (if degree Q p = 0 then 1 else 0) + (if degree Q p = 1 then 1 else 0) := by
    split_ifs <;> omega
  have t := sum_congr (s₁:=univ) rfl ld
  rw [sum_add_distrib,← mul_sum,← card_filter,← card_filter] at t
  exact ⟨count.symm,t⟩

set_option maxHeartbeats 850000 in
theorem ten (lin : Linear Q) (sz : ∀ T ∈ Q, 2 ≤ T.card) (cap : ∀ T ∈ Q, T.card ≤ 3)
    (t : count Q 3 = 11) (top : ∀ p, degree Q p ≤ 4) (sep : apart Q)
    (no : ¬ Colorable Q) : Ten Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F := by
  have six := (sixOrDone lin sz cap t top sep).resolve_right no
  refine ⟨?_,six,(iffNoPlane lin t top sep).mp six⟩
  have small : 3 ≤ loss Q := by
    by_contra! h
    exact no (One.smallLoss lin sz cap t top sep (by omega))
  have pos : 1 ≤ number Q 4 := by
    by_contra! h
    apply no
    apply Five.degreeThree lin sz cap t.ge
    intro p
    have ne : degree Q p ≠ 4 := by
      intro e
      have : 0 < number Q 4 := card_pos.mpr ⟨p,mem_filter.mpr ⟨mem_univ _,e⟩⟩
      omega
    have := top p; omega
  have bound : number Q 4 ≤ 2 := twoMax sep t
  have mass : number Q 3 + 2 * number Q 4 = 7 + loss Q := Pad.excess top t
  obtain ⟨all,lossEq⟩ := countAll top
  have cases : (number Q 0 = 0 ∧ number Q 1 = 3 ∧ number Q 4 = 1) ∨
      (number Q 0 = 1 ∧ number Q 1 = 1 ∧ number Q 4 = 1) ∨
      (number Q 0 = 1 ∧ number Q 1 = 2 ∧ number Q 4 = 1) ∨
      (number Q 0 = 2 ∧ number Q 1 = 0 ∧ number Q 4 = 1) ∨
      (number Q 0 = 0 ∧ number Q 1 = 3 ∧ number Q 4 = 2) ∨
      (number Q 0 = 0 ∧ number Q 1 = 4 ∧ number Q 4 = 2) ∨
      (number Q 0 = 1 ∧ number Q 1 = 1 ∧ number Q 4 = 2) ∨
      (number Q 0 = 1 ∧ number Q 1 = 2 ∧ number Q 4 = 2) ∨
      (number Q 0 = 2 ∧ number Q 1 = 0 ∧ number Q 4 = 2) ∨
      (number Q 0 = 2 ∧ number Q 1 = 1 ∧ number Q 4 = 2) := by
    have z : number Q 0 = 0 ∨ number Q 0 = 1 ∨ number Q 0 = 2 := by omega
    have c : number Q 4 = 1 ∨ number Q 4 = 2 := by omega
    rcases z with j|j|j <;> rcases c with k|k <;> simp [j,k] <;> omega
  unfold Ten Census
  rcases cases with ⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩|⟨j,k,l⟩
  · left; exact ⟨j,k,by omega,by omega,l⟩
  · right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; right; right; right; right; left; exact ⟨j,k,by omega,by omega,l⟩
  · right; right; right; right; right; right; right; right; right; exact ⟨j,k,by omega,by omega,l⟩

def Remaining (Q : Family) := count Q 3 = 11 → (∀ p, degree Q p ≤ 4) → apart Q →
  Ten Q ∧ Six (tri Q) ∧ ¬ ∃ F, Plane Q F

theorem narrow (lin : Linear Q) (sz : ∀ U ∈ Q, 2 ≤ U.card) (cap : ∀ U ∈ Q, U.card ≤ 3)
    (lo : 11 ≤ count Q 3) (hi : count Q 3 ≤ 12)
    (rest : Outstanding Q → Remaining Q → Colorable Q) : Colorable Q := by
  apply Sharp.reduce lin lo hi sz cap
  intro o
  by_contra no
  exact no (rest o (fun t top sep => ten lin sz cap t top sep no))

end DoubleStar
end EFL13M33Three.Outside.Regular.Leaf
