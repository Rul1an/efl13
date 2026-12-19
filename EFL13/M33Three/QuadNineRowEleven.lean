module
public import EFL13.M33Three.QuadNineRowTwelve
public import EFL13.M33Three.QuadNineRowGAll
public import EFL13.M33Three.QuadNineLayerMEnd
public import EFL13.M33Three.QuadNineLayerNEnd
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Linear count)
variable {Q : Family} {L : Line}
theorem eightClosed (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  atEight needA needB (fun T => Bits.fullEight T) Track.handlesM Track.handlesN sz lin hl four cap many dis

theorem elevenClosed (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 11 ≤ count Q 3) (dis : Separated Q L) : Colorable Q := by
  have bound := atMostThree (makeQuad sz lin hl four cap (by omega)) dis
  exact eightClosed sz lin hl four cap (by omega) dis
end EFL13M33Three.QuadNine.NineRows
