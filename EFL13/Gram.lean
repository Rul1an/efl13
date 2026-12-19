module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import EFL13.Crossing
@[expose] public section

/-!
# De Gram-identiteit uit letterlijke incidenties

Claude Fable 5.2, privé. Voor een lineaire familie `F` van puntenverzamelingen en coëfficiënten `c` op de lijnen:

* `som F c x` is de waarde in het punt `x` van de combinatie van incidentierijen met coëfficiënten `c`;
* `vorm F c` is de kwadratische vorm van `H = diag(|L| - 1) - A`, met `A` de disjunctiematrix;
* `gram`: de som over de punten van `som F c x ^ 2` is `(∑ c)^2 + vorm F c`. Dit is `B Bᵀ = J + H`, uitgeschreven
  in incidenties: twee verschillende lijnen delen nul of één punt.
-/

namespace Rangreserve

open Finset EFLResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- De combinatie van incidentierijen met coëfficiënten `c`, in het punt `x`. -/
def som (F : Finset (Finset V)) (c : Finset V → ℚ) (x : V) : ℚ :=
  ∑ a ∈ F, if x ∈ a then c a else 0

/-- De vorm van `H = diag(|L| - 1) - A` op de lijnen van `F`. -/
def vorm (F : Finset (Finset V)) (c : Finset V → ℚ) : ℚ :=
  ∑ a ∈ F, ((a.card : ℚ) - 1) * c a ^ 2 -
    ∑ a ∈ F, ∑ b ∈ F, if a ≠ b ∧ Disjoint a b then c a * c b else 0

/-- **De Gram-identiteit.** -/
theorem gram {F : Finset (Finset V)} (lin : LinearOn F) (c : Finset V → ℚ) :
    ∑ x, som F c x ^ 2 = (∑ a ∈ F, c a) ^ 2 + vorm F c := by
  have h1 : ∀ x, som F c x ^ 2 = ∑ a ∈ F, ∑ b ∈ F, if x ∈ a ∧ x ∈ b then c a * c b else 0 := by
    intro x
    unfold som
    rw [sq, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    by_cases ha : x ∈ a <;> by_cases hb : x ∈ b <;> simp [ha, hb]
  have h2 : ∑ x, som F c x ^ 2 = ∑ a ∈ F, ∑ b ∈ F, c a * c b * ((a ∩ b).card : ℚ) := by
    rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro b _
    have hf : univ.filter (fun x => x ∈ a ∧ x ∈ b) = a ∩ b := by
      ext x
      simp
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, hf]
  have h3 : ∀ a ∈ F, ∀ b ∈ F, c a * c b * ((a ∩ b).card : ℚ) =
      c a * c b + (if a = b then ((a.card : ℚ) - 1) * c a ^ 2 else 0) -
        (if a ≠ b ∧ Disjoint a b then c a * c b else 0) := by
    intro a ha b hb
    by_cases hab : a = b
    · subst hab
      simp only [inter_self, ite_true, ne_eq, not_true_eq_false, false_and, ite_false]
      ring
    · by_cases hd : Disjoint a b
      · have h0 : (a ∩ b).card = 0 := by
          rw [Finset.card_eq_zero]
          exact Finset.disjoint_iff_inter_eq_empty.1 hd
        simp [hab, hd, h0]
      · have h1' : (a ∩ b).card = 1 := by
          apply le_antisymm
          · apply Finset.card_le_one.2
            intro x hx y hy
            obtain ⟨hxa, hxb⟩ := mem_inter.1 hx
            obtain ⟨hya, hyb⟩ := mem_inter.1 hy
            exact lin a ha b hb hab hxa hxb hya hyb
          · exact Finset.card_pos.2 (Finset.not_disjoint_iff_nonempty_inter.1 hd)
        simp [hab, hd, h1']
  rw [h2, Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => h3 a ha b hb))]
  unfold vorm
  have h4 : ∑ a ∈ F, ∑ b ∈ F, c a * c b = (∑ a ∈ F, c a) ^ 2 := by
    rw [sq, Finset.sum_mul_sum]
  have h5 : ∑ a ∈ F, ∑ b ∈ F, (if a = b then ((a.card : ℚ) - 1) * c a ^ 2 else 0) =
      ∑ a ∈ F, ((a.card : ℚ) - 1) * c a ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_ite_eq, ite_eq_left ha]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h4, h5]
  ring

end Rangreserve

