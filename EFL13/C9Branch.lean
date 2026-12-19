module
public import EFL13.C9.C9Census
@[expose] public section

namespace EFL13Geometry

/-- The actual census condition can be tested at any six-point line of the space. -/
def hasC9Anchor (Q : Family) : Prop :=
  ∃ L ∈ Q, L.card = 6 ∧ EFL13C9Census.C9 Q L

theorem color_of_c9_anchor {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : hasC9Anchor Q) : EFL13Completion.Colorable Q := by
  obtain ⟨L, member, six, c9⟩ := h
  exact EFL13C9Census.c9_census_colorable ⟨size, linear, cover⟩ member six c9

theorem color_by_c9_or_remainder {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q)
    (remaining : ¬ hasC9Anchor Q → EFL13Completion.Colorable Q) : EFL13Completion.Colorable Q := by
  by_cases c9 : hasC9Anchor Q
  · exact color_of_c9_anchor size linear cover c9
  · exact remaining c9

end EFL13Geometry
