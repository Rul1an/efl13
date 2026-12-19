module
public import EFL13.R6.K0Census
@[expose] public section

namespace EFL13Geometry

/-- Some six-point anchor satisfies both zero conditions of the original census. -/
def hasC0Anchor (Q : Family) : Prop :=
  ∃ L ∈ Q, L.card = 6 ∧ EFL13K0Census.C0 Q L

theorem color_of_c0_anchor {Q : Family} (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : Linear Q) (cover : Covers Q) (h : hasC0Anchor Q) : EFL13Completion.Colorable Q := by
  obtain ⟨L,hl,six,c0⟩ := h
  exact EFL13K0Census.c0_colorable ⟨size,linear,cover⟩ hl six c0

end EFL13Geometry
