module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544012Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544012
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice0x0 : Batch.screen true 393 10 10 (((avoidFirst c0 r4).drop 0).take 397) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem slice0x397 : Batch.screen true 393 10 10 (((avoidFirst c0 r4).drop 397).take 346) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem row0 : Cover [c0] (avoidFirst c0 r4) (avoidFirst c0 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 0 397 slice0x0
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 397 346 slice0x397
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544012
