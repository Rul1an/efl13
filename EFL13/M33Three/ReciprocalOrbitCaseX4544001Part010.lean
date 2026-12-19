module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544001Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544001
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice10x0 : Batch.screen true 393 10 10 (((avoidFirst c10 r4).drop 0).take 535) [c10] (avoidFirst c10 r4) = true := by decide +kernel
theorem slice10x535 : Batch.screen true 393 10 10 (((avoidFirst c10 r4).drop 535).take 16) [c10] (avoidFirst c10 r4) = true := by decide +kernel
theorem row10 : Cover [c10] (avoidFirst c10 r4) (avoidFirst c10 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c10 r4) 0 535 slice10x0
  apply Batch.Wide.rectangle (avoidFirst c10 r4) 535 16 slice10x535
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544001
