module
public import EFL13.M33Three.QuadNineLowAll
public import EFL13.M33Three.QuadNineRowEleven
@[expose] public section
namespace EFL13M33Three.QuadNine.NineRows
open Finset LL EFL13Completion
open EFL13Geometry (Family)
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192
open EFL13Geometry (Linear count)
theorem separatedClosed {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 8 ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  eightFromLow Track.haveLow sz lin hl four cap many dis
    (fun h => eightClosed sz lin hl four cap h dis)

end EFL13M33Three.QuadNine.NineRows
