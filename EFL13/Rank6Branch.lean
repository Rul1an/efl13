module
public import EFL13.R6.Rank6
@[expose] public section

/-!
# Rang-6-tak voor de eindstelling (Claude, 9 december 2026)

`EFL13Rank6.rank6_colorable` (Antigravity, `outputs/gemini-rang6-volledig`, onafhankelijk
geaudit in `outputs/claude-r6-kpos/AUDIT.md`) geeft de verplichting `long` van
`Erdos19.thirteen_of_case_colourings`.
-/

namespace EFL13Geometry

theorem long_from_rank6 (Q : Family) (size : ∀ a ∈ Q, 2 ≤ a.card) (linear : Linear Q)
    (cover : Covers Q) (six : ∃ A ∈ Q, A.card = 6) : EFL13Completion.Colorable Q := by
  obtain ⟨A, hA, h6⟩ := six
  exact EFL13Rank6.rank6_colorable ⟨size, linear, cover⟩ hA h6

end EFL13Geometry
