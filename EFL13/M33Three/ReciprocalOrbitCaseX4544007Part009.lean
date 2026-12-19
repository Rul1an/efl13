module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544007Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice9x0 : Batch.screen true 387 10 10 (((avoidFirst c9 r4).drop 0).take 503) [c9] (avoidFirst c9 r4) = true := by decide +kernel
theorem slice9x503 : Batch.screen true 387 10 10 (((avoidFirst c9 r4).drop 503).take 83) [c9] (avoidFirst c9 r4) = true := by decide +kernel
theorem row9 : Cover [c9] (avoidFirst c9 r4) (avoidFirst c9 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c9 r4) 0 503 slice9x0
  apply Batch.Wide.rectangle (avoidFirst c9 r4) 503 83 slice9x503
  exact Batch.rectLast (by decide +kernel)
theorem slice10x0 : Batch.screen true 387 10 10 (((avoidFirst c10 r4).drop 0).take 497) [c10] (avoidFirst c10 r4) = true := by decide +kernel
theorem slice10x497 : Batch.screen true 387 10 10 (((avoidFirst c10 r4).drop 497).take 96) [c10] (avoidFirst c10 r4) = true := by decide +kernel
theorem row10 : Cover [c10] (avoidFirst c10 r4) (avoidFirst c10 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c10 r4) 0 497 slice10x0
  apply Batch.Wide.rectangle (avoidFirst c10 r4) 497 96 slice10x497
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544007
