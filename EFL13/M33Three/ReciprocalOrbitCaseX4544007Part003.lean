module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544007Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice3x0 : Batch.screen true 387 10 10 (((avoidFirst c3 r4).drop 0).take 491) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem slice3x491 : Batch.screen true 387 10 10 (((avoidFirst c3 r4).drop 491).take 109) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem row3 : Cover [c3] (avoidFirst c3 r4) (avoidFirst c3 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 0 491 slice3x0
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 491 109 slice3x491
  exact Batch.rectLast (by decide +kernel)
theorem slice4x0 : Batch.screen true 387 10 10 (((avoidFirst c4 r4).drop 0).take 515) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem slice4x515 : Batch.screen true 387 10 10 (((avoidFirst c4 r4).drop 515).take 57) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem row4 : Cover [c4] (avoidFirst c4 r4) (avoidFirst c4 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 0 515 slice4x0
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 515 57 slice4x515
  exact Batch.rectLast (by decide +kernel)
theorem slice5x0 : Batch.screen true 387 10 10 (((avoidFirst c5 r4).drop 0).take 490) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem slice5x490 : Batch.screen true 387 10 10 (((avoidFirst c5 r4).drop 490).take 111) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem row5 : Cover [c5] (avoidFirst c5 r4) (avoidFirst c5 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 0 490 slice5x0
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 490 111 slice5x490
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544007
