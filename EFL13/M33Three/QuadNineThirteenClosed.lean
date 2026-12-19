module
public import EFL13.M33Three.QuadNinePanelBank1
public import EFL13.M33Three.QuadNinePanelBank4
public import EFL13.M33Three.QuadNineWideEnd
@[expose] public section
namespace EFL13M33Three.QuadNine.Panel
set_option maxHeartbeats 32000000
set_option maxRecDepth 8192
open Finset LL EFL13Completion
open EFL13Geometry (Family Linear count)
theorem thirteen {Q : Family} {L : Line}
    (sz : ∀ M ∈ Q, 2 ≤ M.card) (lin : Linear Q)
    (hl : L ∈ Q) (four : L.card = 4) (cap : ∀ M ∈ Q, M ≠ L → M.card ≤ 3)
    (many : 13 ≤ count Q 3) (dis : Separated Q L) : Colorable Q :=
  thirteenViaWide bank1 bank4 sz lin hl four cap many dis
end EFL13M33Three.QuadNine.Panel
