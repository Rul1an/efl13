module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544010
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice2x0 : Batch.screen true 381 10 10 (((avoidFirst c2 r4).drop 0).take 436) [c2] (avoidFirst c2 r4) = true := by decide +kernel
theorem slice2x436 : Batch.screen true 381 10 10 (((avoidFirst c2 r4).drop 436).take 240) [c2] (avoidFirst c2 r4) = true := by decide +kernel
theorem row2 : Cover [c2] (avoidFirst c2 r4) (avoidFirst c2 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c2 r4) 0 436 slice2x0
  apply Batch.Wide.rectangle (avoidFirst c2 r4) 436 240 slice2x436
  exact Batch.rectLast (by decide +kernel)
theorem slice3x0 : Batch.screen true 381 10 10 (((avoidFirst c3 r4).drop 0).take 442) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem slice3x442 : Batch.screen true 381 10 10 (((avoidFirst c3 r4).drop 442).take 225) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem row3 : Cover [c3] (avoidFirst c3 r4) (avoidFirst c3 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 0 442 slice3x0
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 442 225 slice3x442
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544010
