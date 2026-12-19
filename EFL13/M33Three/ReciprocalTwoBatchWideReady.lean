module
public import EFL13.M33Three.ReciprocalTwoBatchWideStage6433
public import EFL13.M33Three.ReciprocalTwoBatchWideStage5433
public import EFL13.M33Three.ReciprocalTwoBatchWideStage5443
public import EFL13.M33Three.ReciprocalTwoBatchWideStage4443
public import EFL13.M33Three.ReciprocalTwoBatchWideStage3053
public import EFL13.M33Three.ReciprocalTwoBatchWideStage4224
public import EFL13.M33Three.ReciprocalTwoBatchWideStage3224
public import EFL13.M33Three.ReciprocalTwoBatchWideStage2224
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10
set_option maxHeartbeats 9600000
set_option maxRecDepth 12288
open EFL13Geometry EFL13Completion Outside
theorem allWide17 : WideTables17 := ⟨layerWide6433,layerWide5433,layerWide5443,layerWide4443,layerWide3053,layerWide4224,layerWide3224,layerWide2224⟩
theorem remaining44 {Q : Family} (lin : Linear Q) (sz : ∀ M ∈ Q, 2 ≤ M.card)
    (cap : ∀ M ∈ Q, M.card ≤ 3) (t : count Q 3 = 17) (bad : ¬ Colorable Q) :
    ∃ T a b c, Centre60 (completion Q) T a b c ∧
      (degree (completion Q) a,degree (completion Q) b,degree (completion Q) c,
        (Outside.away (completion Q) T).card) ∈ rest17 :=
  afterWide17 allWide17 lin sz cap t bad
end EFL13M33Three.QuadNine.Walk10
