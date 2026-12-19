module
public import EFL13.M33Three.QuadNineRowEndA
public import EFL13.M33Three.QuadNineRowEndB
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
open LL EFL13Completion
open EFL13M33Three.Vacancy (outer)
open EFL13Geometry (Family Linear count)

theorem nineClosed {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 9 + (outer Q L).card ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  nine needA needB sz lin hl four cap many dis

end EFL13M33Three.QuadNine.NineRows
