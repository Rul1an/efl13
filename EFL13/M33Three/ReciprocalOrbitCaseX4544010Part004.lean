module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544010
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice4x0 : Batch.screen true 381 10 10 (((avoidFirst c4 r4).drop 0).take 436) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem slice4x436 : Batch.screen true 381 10 10 (((avoidFirst c4 r4).drop 436).take 240) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem row4 : Cover [c4] (avoidFirst c4 r4) (avoidFirst c4 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 0 436 slice4x0
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 436 240 slice4x436
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544010
