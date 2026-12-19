module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544012Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544012
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice3x0 : Batch.screen true 393 10 10 (((avoidFirst c3 r4).drop 0).take 400) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem slice3x400 : Batch.screen true 393 10 10 (((avoidFirst c3 r4).drop 400).take 337) [c3] (avoidFirst c3 r4) = true := by decide +kernel
theorem row3 : Cover [c3] (avoidFirst c3 r4) (avoidFirst c3 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 0 400 slice3x0
  apply Batch.Wide.rectangle (avoidFirst c3 r4) 400 337 slice3x400
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544012
