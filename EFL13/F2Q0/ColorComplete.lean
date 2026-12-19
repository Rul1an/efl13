module
public import EFL13.F2Q0.ColorAtlas
public import EFL13.F2Q0.CoverComplete
@[expose] public section

namespace EFLF2Q0
open EFL13Geometry

/-- Two 5-lines and no 4-line in a linear family of rank at most five on 13 points. -/
theorem f2q0_colorable {Q : Family}
    (size : ∀ L ∈ Q, 2 ≤ L.card) (lin : Linear Q)
    (cap : ∀ L ∈ Q, L.card ≤ 5) (fives : count Q 5 = 2) (noQuads : count Q 4 = 0) :
    EFL13Completion.Colorable Q :=
  f2q0_colorable_of_template_cover template_cover size lin cap fives noQuads

end EFLF2Q0
