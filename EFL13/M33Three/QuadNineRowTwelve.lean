module
public import EFL13.M33Three.QuadNineRowNine
public import EFL13.M33Three.QuadNineRowBoundary
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Linear count)
theorem twelveClosed {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 12 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have bound := atMostThree (makeQuad sz lin hl four cap (by omega)) dis
  exact nineClosed sz lin hl four cap (by omega) dis
end EFL13M33Three.QuadNine.NineRows
