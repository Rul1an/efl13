module
public import EFL13.Geometry
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Module.NatInt

@[expose] public section
namespace EFL13M33Three.Vacancy
open Finset

/-- p anchored pairs, s exterior triples. The two incidence counts at
x use respectively a x and 2*d x different neighbours outside the base. -/
theorem capacity {X : Type} (V : Finset X) (eight : V.card = 8) (a d : X → ℕ)
    (p s e u : ℕ) (many : 14 ≤ p+s)
    (ac : ∑ x ∈ V, a x = 2*p) (dc : ∑ x ∈ V, d x = 3*s)
    (row : p+4*e+3*u ≤ 20)
    (edges : ∀ x ∈ V, a x + 2*d x ≤ 7)
    (anchors : ∀ x ∈ V, a x + e ≤ 5) :
    s ≤ 7 ∧ e ≤ 2 ∧ 4*e+3*u ≤ 6+s := by
  have bound : ∑ x ∈ V, (a x + 2*d x) ≤ ∑ _x ∈ V, 7 :=
    sum_le_sum edges
  rw [sum_add_distrib,← mul_sum,ac,dc,sum_const,smul_eq_mul,eight] at bound
  refine ⟨by omega,?_,by omega⟩
  by_contra! three
  have le : ∑ x ∈ V, (a x + d x) ≤ ∑ _x ∈ V, 4 := by
    apply sum_le_sum
    intro x hx
    have h1 := edges x hx
    have h2 := anchors x hx
    omega
  rw [sum_add_distrib,ac,dc,sum_const,smul_eq_mul,eight] at le
  omega

/-- Vacancies on the two ends of a singleton row, after e repairs
per vertex of the distinguished triple. -/
theorem endpoint_bound (s e ta tb ra rb : ℕ)
    (once : ta+tb ≤ s) (one : ra+rb ≤ 1) :
    (ta+ra-e*ra)+(tb+rb-e*rb) ≤ s+(if e=0 then 1 else 0) := by
  have a : ra=0 ∨ ra=1 := by omega
  have b : rb=0 ∨ rb=1 := by omega
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;>
    simp only [mul_zero,mul_one] <;> split <;> omega

/-- Either there are enough options for every singleton, or a small
repair on U suffices, or at s=3 three singletons require a Hall test. -/
theorem shortage (s e u choices shadeMiss : ℕ) (two : 2 ≤ s)
    (cap : 4*e+3*u ≤ 6+s) (few : e ≤ 2)
    (shade : shadeMiss ≤ 6)
    (lower : 3*s+3 ≤ choices+3*e+s+(if e=0 then 1 else 0)+shadeMiss) :
    u ≤ choices ∨
    (e=0 ∧ s=2 ∧ u ≤ 2) ∨
    (e=1 ∧ s ≤ 3 ∧ u ≤ 1) ∨
    (s=3 ∧ e=0 ∧ u=3 ∧ choices=2 ∧ shadeMiss=6) := by
  split at lower <;> omega

/-- For s=3 at most two singleton rows can have a colour absent
at six points. Such colours are private to the corresponding pair. -/
theorem third (r b g : ℕ) (total : r+b+g ≤ 12) : r < 6 ∨ b < 6 ∨ g < 6 := by omega

end EFL13M33Three.Vacancy
