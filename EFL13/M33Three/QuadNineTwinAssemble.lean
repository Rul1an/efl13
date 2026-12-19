module
public import EFL13.M33Three.QuadNineTwinColor
public import EFL13.M33Three.QuadNineFourteenSplit
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

open EFL13M33Three.Vacancy (deg)
theorem assemble4433 {H : Family} {es : List ℕ} {W : Board} {cap : ℕ} {blocks : Blocks}
    (ls : Listed H es) (tr : ∀ M ∈ H, M.card = 3)
    (ok : check es W = true) (tab : Checks W (pool es W) cap blocks) (r : Route H cap blocks)
    (deg0 : deg H 0 = cap+1) : Supply4433 H := by
  intro R g dis hot
  rw [deg0] at hot
  have mass : (∑ x, cost (R x)) ≤ cap := by
    simp only [cost,← sum_filter,sum_const,smul_eq_mul,mul_one]
    exact Nat.le_of_lt_succ hot
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, ← Nat.add_assoc] at mass
  change cost (R 0) + cost (R 1) + cost (R 2) + cost (R 3) ≤ cap at mass
  have a : Valid H (R 0) 4 := by simpa using g 0
  have b : Valid H (R 1) 4 := by simpa using g 1
  have c : Valid H (R 2) 3 := by simpa using g 2
  have u : Valid H (R 3) 3 := by simpa using g 3
  have paint : Paintable H (R 0) (R 1) (R 2) (R 3) := by
    by_cases ca : 1 < cap ∨ (0 : Point) ∉ support (R 0)
    · exact moveBack ls tr ok tab r a b c u (dis _ _ (by decide)) (dis _ _ (by decide))
        (dis _ _ (by decide)) (dis _ _ (by decide)) (dis _ _ (by decide)) (dis _ _ (by decide)) mass ca
    have cb : (0 : Point) ∉ support (R 1) := by
      intro h1
      push Not at ca
      have ha : cost (R 0) = 1 := ite_eq_left ca.2
      have hb : cost (R 1) = 1 := ite_eq_left h1
      omega
    exact flip (moveBack ls tr ok tab r b a c u (dis _ _ (by decide)) (dis _ _ (by decide))
      (dis _ _ (by decide)) (dis _ _ (by decide)) (dis _ _ (by decide)) (dis _ _ (by decide))
      (by omega) (.inr cb))
  obtain ⟨col,w,h0,h1,h2,h3⟩ := paint
  refine ⟨col,w,?_⟩
  intro i
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
end EFL13M33Three.QuadNine.Stripe3.Two.Next.Twin
