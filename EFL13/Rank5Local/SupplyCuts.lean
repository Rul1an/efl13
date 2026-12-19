module
public import EFL13.Rank5Local.SupplyHall
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
@[expose] public section

namespace EFLSupplyHall
open Finset
variable {A Y I J : Type*} [DecidableEq A] [DecidableEq Y] [Fintype Y] [Fintype I] [Fintype J]

/-- Column subsets are eliminated pointwise. Only an anchor subset must be checked.
In particular, on five anchors there are 32 inequalities. -/
theorem cuts_of_min (allowed : Finset (A × Y)) (row : I → A) (block : J → Y)
    (d : Y → Nat)
    (cols : ∀ y, d y + multiplicity block y = (allowed.filter (fun e => e.2 = y)).card)
    (small : ∀ a : Finset A, ((univ : Finset I).filter (row · ∈ a)).card ≤
      ∑ y : Y, min (d y) (allowed.filter (fun e => e.1 ∈ a ∧ e.2 = y)).card) :
    ∀ (a : Finset A) (b : Finset Y), ((univ : Finset I).filter (row · ∈ a)).card +
      ((univ : Finset J).filter (block · ∈ b)).card ≤
      (allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b)).card := by
  classical
  intro a b
  let B := (univ : Finset J).filter (block · ∈ b)
  let N := allowed.filter (fun e => e.1 ∈ a ∨ e.2 ∈ b)
  have byB : B.card = ∑ y : Y, (B.filter (fun t => block t = y)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  have byN : N.card = ∑ y : Y, (N.filter (fun t => t.2 = y)).card :=
    card_eq_sum_card_fiberwise (fun _ _ => mem_univ _)
  change _ + B.card ≤ N.card
  rw [byB,byN]
  apply le_trans (Nat.add_le_add_right (small a) _)
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hy : y ∈ b
  · have eqB : B.filter (fun j => block j = y) = univ.filter (fun j => block j = y) := by
      ext j; by_cases h : block j = y <;> simp [B,h,hy]
    have eqN : N.filter (fun e => e.2 = y) = allowed.filter (fun e => e.2 = y) := by
      ext e; by_cases h : e.2 = y <;> simp [N,h,hy]
    rw [eqB,eqN,← cols y]
    exact Nat.add_le_add_right (min_le_left _ _) _
  · have eqB : B.filter (fun j => block j = y) = ∅ := by
      ext j; by_cases h : block j = y <;> simp [B,h,hy]
    have eqN : N.filter (fun e => e.2 = y) = allowed.filter (fun e => e.1 ∈ a ∧ e.2 = y) := by
      ext e; by_cases h : e.2 = y <;> simp [N,h,hy]
    rw [eqB,card_empty,Nat.add_zero,eqN]
    exact min_le_right _ _

end EFLSupplyHall
