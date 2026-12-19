module
public import EFL13.M33Three.QuadNineForkLimit
public import EFL13.M33Three.QuadNineTwinFinish
@[expose] public section
namespace EFL13M33Three.QuadNine
open Cells Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
open EFL13M33Three.Vacancy (outer)
variable {Q : Family} {L : Line}
theorem seventeenAtMostThree
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 17 ≤ count Q 3) (few : (outer Q L).card ≤ 3) : Colorable Q :=
  atMostThreeFromTables pairedThree sz lin hl four cap many few

theorem Quad.seventeenThreeClosed (S : Quad Q L) (total : count Q 3 = 17)
    (n : (outer Q L).card = 3) : Colorable Q :=
  S.threeFromTables total n pairedThree
end EFL13M33Three.QuadNine
