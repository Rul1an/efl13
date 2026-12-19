module
public import EFL13.M33Three.ReciprocalTwoBatchSlimStage4452
public import EFL13.M33Three.ReciprocalTwoBatchSlimStage5442
public import EFL13.M33Three.ReciprocalTwoBatchSlimStage6442
public import EFL13.M33Three.ReciprocalTwoBatchWideReady
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion Outside
theorem seventeenAll {Q : Family} (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) : Colorable Q :=
  seventeenFromTables allWide17 layerSlim6442 layerSlim5442 layerSlim4452 lin sz cap t
end EFL13M33Three.QuadNine.Walk10
