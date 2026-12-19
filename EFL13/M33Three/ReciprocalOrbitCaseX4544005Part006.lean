module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544005Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544005
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice6x0 : Batch.screen true 378 10 10 (((avoidFirst c6 r4).drop 0).take 438) [c6] (avoidFirst c6 r4) = true := by decide +kernel
theorem slice6x438 : Batch.screen true 378 10 10 (((avoidFirst c6 r4).drop 438).take 235) [c6] (avoidFirst c6 r4) = true := by decide +kernel
theorem row6 : Cover [c6] (avoidFirst c6 r4) (avoidFirst c6 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c6 r4) 0 438 slice6x0
  apply Batch.Wide.rectangle (avoidFirst c6 r4) 438 235 slice6x438
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544005
