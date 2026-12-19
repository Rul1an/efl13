module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544012Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544012
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice4x0 : Batch.screen true 393 10 10 (((avoidFirst c4 r4).drop 0).take 400) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem slice4x400 : Batch.screen true 393 10 10 (((avoidFirst c4 r4).drop 400).take 337) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem row4 : Cover [c4] (avoidFirst c4 r4) (avoidFirst c4 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 0 400 slice4x0
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 400 337 slice4x400
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544012
