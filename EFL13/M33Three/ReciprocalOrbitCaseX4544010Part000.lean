module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544010Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544010
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice0x0 : Batch.screen true 381 10 10 (((avoidFirst c0 r4).drop 0).take 435) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem slice0x435 : Batch.screen true 381 10 10 (((avoidFirst c0 r4).drop 435).take 242) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem row0 : Cover [c0] (avoidFirst c0 r4) (avoidFirst c0 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 0 435 slice0x0
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 435 242 slice0x435
  exact Batch.rectLast (by decide +kernel)
theorem slice1x0 : Batch.screen true 381 10 10 (((avoidFirst c1 r4).drop 0).take 442) [c1] (avoidFirst c1 r4) = true := by decide +kernel
theorem slice1x442 : Batch.screen true 381 10 10 (((avoidFirst c1 r4).drop 442).take 224) [c1] (avoidFirst c1 r4) = true := by decide +kernel
theorem row1 : Cover [c1] (avoidFirst c1 r4) (avoidFirst c1 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c1 r4) 0 442 slice1x0
  apply Batch.Wide.rectangle (avoidFirst c1 r4) 442 224 slice1x442
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544010
