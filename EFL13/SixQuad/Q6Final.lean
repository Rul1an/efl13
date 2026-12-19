module
public import EFL13.SixQuad.Q6Case0.Integrated
public import EFL13.SixQuad.Q6Case1.Integrated
public import EFL13.SixQuad.Q6Case2.Integrated
public import EFL13.SixQuad.Q6Case3.Integrated
public import EFL13.SixQuad.Q6Case4.Integrated
public import EFL13.SixQuad.Q6Case5.Integrated
public import EFL13.SixQuad.Q6Case6.Integrated
public import EFL13.SixQuad.Q6Apply
@[expose] public section


namespace EFLQ6
open Finset EFLLeeg15

theorem full_coverage : Coverage := by
  intro k hk T hT
  interval_cases k
  · exact cover0 T hT
  · exact cover1 T hT
  · exact cover2 T hT
  · exact cover3 T hT
  · exact cover4 T hT
  · exact cover5 T hT
  · exact cover6 T hT

theorem type16_degenerate (Q : Finset Line) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (five : (Q.filter (fun L => L.card = 5)).card = 1)
    (six : (Q.filter (fun L => L.card = 4)).card = 6) : EFLF3.Degenerate 12 Q := by
  exact type16_from_coverage full_coverage Q size linear cap five six

theorem type16_colour (Q : Finset Line) (size : ∀ L ∈ Q, 2 ≤ L.card)
    (linear : ∀ L ∈ Q, ∀ M ∈ Q, L ≠ M → (L ∩ M).card ≤ 1)
    (cap : ∀ L ∈ Q, L.card ≤ 5)
    (five : (Q.filter (fun L => L.card = 5)).card = 1)
    (six : (Q.filter (fun L => L.card = 4)).card = 6) :
    ∃ col : ↥Q → Fin 13, ∀ L M, L ≠ M → (∃ x, x ∈ L.val ∧ x ∈ M.val) → col L ≠ col M :=
  EFLF3.subtype_colour (EFLF3.colour_of_degenerate (type16_degenerate Q size linear cap five six))

end EFLQ6
