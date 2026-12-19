module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544001
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem row7 : Batch.screen true 393 10 10 [c7] (avoidFirst c7 r4) (avoidFirst c7 r4) = true := by decide +kernel
theorem slice8x0 : Batch.screen true 393 10 10 (((avoidFirst c8 r4).drop 0).take 535) [c8] (avoidFirst c8 r4) = true := by decide +kernel
theorem slice8x535 : Batch.screen true 393 10 10 (((avoidFirst c8 r4).drop 535).take 16) [c8] (avoidFirst c8 r4) = true := by decide +kernel
theorem row8 : Cover [c8] (avoidFirst c8 r4) (avoidFirst c8 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c8 r4) 0 535 slice8x0
  apply Batch.Wide.rectangle (avoidFirst c8 r4) 535 16 slice8x535
  exact Batch.rectLast (by decide +kernel)
theorem slice9x0 : Batch.screen true 393 10 10 (((avoidFirst c9 r4).drop 0).take 531) [c9] (avoidFirst c9 r4) = true := by decide +kernel
theorem slice9x531 : Batch.screen true 393 10 10 (((avoidFirst c9 r4).drop 531).take 24) [c9] (avoidFirst c9 r4) = true := by decide +kernel
theorem row9 : Cover [c9] (avoidFirst c9 r4) (avoidFirst c9 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c9 r4) 0 531 slice9x0
  apply Batch.Wide.rectangle (avoidFirst c9 r4) 531 24 slice9x531
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544001
