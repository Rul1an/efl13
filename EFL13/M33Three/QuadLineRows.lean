module
public import EFL13.M33Three.QuadMiddleRows
public import EFL13.M33Three.QuadWeightedRows
@[expose] public section

namespace EFLTwoQuadTypes.Actual
open EFL13Geometry EFL13Completion EFL13M33Three EFL13M33Stars Finset

/-- Pair coverage fixes the number of triples from the line count. -/
theorem two_quad_budget {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (two : count Q 4 = 2) : Q.card + 2 * count Q 3 = 68 := by
  have per (L) (hl : L ∈ Q) : L.card.choose 2 =
      1 + (if L.card = 3 then 2 else 0) + (if L.card = 4 then 5 else 0) := by
    have lo := sz L hl
    have hi := cap L hl
    have cases : L.card = 2 ∨ L.card = 3 ∨ L.card = 4 := by omega
    rcases cases with h | h | h <;> rw [h] <;> decide
  have eq := sum_congr rfl per
  rw [pair_count Q lin cov] at eq
  simp only [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at eq
  change 78 = Q.card + count Q 3 * 2 + count Q 4 * 5 at eq
  omega

inductive QuadRow where | m34 | m36 | m38 | m40

def QuadRow.lines : QuadRow → Nat
  | .m34 => 34 | .m36 => 36 | .m38 => 38 | .m40 => 40

def QuadRow.colours : QuadRow → List (List Nat)
  | .m34 => colourTargets true | .m36 => middleTargets true
  | .m38 => middleTargets false | .m40 => colourTargets false

/-- The caller specifies the number of lines. All triple and centre counts are derived. -/
theorem by_line_count (row : QuadRow) {Q : Family} (sz : ∀ L ∈ Q, 2 ≤ L.card)
    (cap : ∀ L ∈ Q, L.card ≤ 4) (lin : Linear Q) (cov : Covers Q)
    (lines : Q.card = row.lines) (two : count Q 4 = 2)
    (away : CoreSol (decoded [15,480])) (touch : ∀ r ∈ row.colours, CoreSol (decoded r)) :
    Colorable Q := by
  have budget := two_quad_budget sz cap lin cov two
  cases row with
  | m34 => exact weighted_rows true sz cap lin cov (show 17 ≤ count Q 3 by simp [QuadRow.lines] at lines; omega) two away touch
  | m36 => exact middle_rows true sz cap lin cov (show 16 ≤ count Q 3 by simp [QuadRow.lines] at lines; omega) two away touch
  | m38 => exact middle_rows false sz cap lin cov (show 15 ≤ count Q 3 by simp [QuadRow.lines] at lines; omega) two away touch
  | m40 => exact weighted_rows false sz cap lin cov (show 14 ≤ count Q 3 by simp [QuadRow.lines] at lines; omega) two away touch

end EFLTwoQuadTypes.Actual
