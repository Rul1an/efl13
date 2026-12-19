module
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Order.Interval.Finset.Fin
@[expose] public section

namespace EFLPairs
open Finset

abbrev Line (n : ℕ) := Finset (Fin n)
abbrev Family (n : ℕ) := Finset (Line n)

def Proper {n : ℕ} (F : Family n) (c : Line n → Fin n) : Prop :=
  ∀ L ∈ F, ∀ M ∈ F, L ≠ M → (L ∩ M).Nonempty → c L ≠ c M

/-- Two-point lines are coloured by the sum of their labels in the cyclic group. -/
def sumLabel {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) (L : Line n) : Fin n :=
  ∑ x ∈ L, σ x

private theorem other_endpoint {n : ℕ} {L : Line n} {x : Fin n}
    (size : L.card = 2) (hx : x ∈ L) : ∃ y, x ≠ y ∧ L = {x,y} := by
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp size
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b,hab,rfl⟩
  · exact ⟨a,Ne.symm hab,by simp [pair_comm]⟩

private theorem sums_distinct {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n))
    {L M : Line n} (hl : L.card = 2) (hm : M.card = 2) (hne : L ≠ M)
    (meet : (L ∩ M).Nonempty) : sumLabel σ L ≠ sumLabel σ M := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨y,hxy,rfl⟩ := other_endpoint hl (mem_inter.mp hx).1
  obtain ⟨z,hxz,rfl⟩ := other_endpoint hm (mem_inter.mp hx).2
  intro eq
  have hh : σ x + σ y = σ x + σ z := by simpa [sumLabel,hxy,hxz] using eq
  exact hne (σ.injective (add_left_cancel hh) ▸ rfl)

theorem pairs_coloured {n : ℕ} [NeZero n] (F : Family n)
    (sizes : ∀ L ∈ F, L.card = 2) : Proper F (sumLabel (Equiv.refl _)) := by
  intro L hl M hm
  exact sums_distinct _ (sizes _ hl) (sizes _ hm)

private theorem label_interval {n : ℕ} [NeZero n] (A : Line n) (ha : A.Nonempty) :
    ∃ (r : Fin n) (σ : Equiv.Perm (Fin n)), ∀ x, x ∈ A ↔ σ x ≤ r := by
  have pos := card_pos.mpr ha
  have bound : A.card ≤ n := by simpa using card_le_univ A
  let r : Fin n := ⟨A.card-1, by omega⟩
  have eq : A.card = (Iic r).card := by rw [Fin.card_Iic]; dsimp [r]; omega
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_map_finset_eq A (Iic r) eq
  refine ⟨r,σ,fun x => ?_⟩
  have hx : σ x ∈ A.map σ.toEmbedding ↔ x ∈ A := by simp
  simpa [hσ] using hx.symm

private theorem reserved {n : ℕ} [NeZero n] {A L : Line n} {r : Fin n}
    {σ : Equiv.Perm (Fin n)} (interval : ∀ x, x ∈ A ↔ σ x ≤ r)
    (two : L.card = 2) (linear : (A ∩ L).card ≤ 1) (meet : (A ∩ L).Nonempty) :
    r ≠ sumLabel σ L := by
  obtain ⟨x,hx⟩ := meet
  obtain ⟨inA,inL⟩ := mem_inter.mp hx
  obtain ⟨y,hxy,rfl⟩ := other_endpoint two inL
  have hxle : (σ x).val ≤ r.val := (interval x).mp inA
  let z : Fin n := ⟨r.val-(σ x).val, by have := r.isLt; omega⟩
  have hz : σ x + z = r := by
    apply Fin.ext
    change ((σ x).val + (r.val-(σ x).val)) % n = r.val
    rw [Nat.add_sub_of_le hxle, Nat.mod_eq_of_lt r.isLt]
  intro collision
  have he : σ x + σ y = σ x + z := by simpa [sumLabel,hxy,hz] using collision.symm
  have eqz : σ y = z := add_left_cancel he
  have inAy := (interval y).mpr (show σ y ≤ r by rw [eqz]; exact Nat.sub_le ..)
  have incl : ({x,y} : Line n) ⊆ A := insert_subset_iff.mpr ⟨inA,singleton_subset_iff.mpr inAy⟩
  rw [inter_eq_right.mpr incl,two] at linear
  omega

/-- Label A by a contiguous interval 0,...,r, and give A its end label r.
If x in A lies on a crossing pair, the only partner producing r is r-x, still in A. -/
theorem one_anchor_coloured {n : ℕ} [NeZero n] (F : Family n) (A : Line n)
    (ha : A.Nonempty)
    (sizes : ∀ L ∈ F, L ≠ A → L.card = 2)
    (linear : ∀ L ∈ F, L ≠ A → (A ∩ L).card ≤ 1) :
    ∃ c : Line n → Fin n, Proper F c := by
  obtain ⟨r,σ,interval⟩ := label_interval A ha
  let c (L : Line n) := if L = A then r else sumLabel σ L
  refine ⟨c,?_⟩
  intro L hl M hm diff meet
  by_cases hL : L = A
  · subst L
    simpa [c,diff.symm] using reserved interval (sizes M hm diff.symm) (linear M hm diff.symm) meet
  by_cases hM : M = A
  · subst M
    have swapped : (A ∩ L).Nonempty := inter_comm L A ▸ meet
    simpa [c,hL] using (reserved interval (sizes L hl hL) (linear L hl hL) swapped).symm
  simpa [c,hL,hM] using sums_distinct σ (sizes L hl hL) (sizes M hm hM) diff meet

end EFLPairs
