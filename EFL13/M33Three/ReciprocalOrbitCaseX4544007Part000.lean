module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544007Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice0x0 : Batch.screen true 387 10 10 (((avoidFirst c0 r4).drop 0).take 516) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem slice0x516 : Batch.screen true 387 10 10 (((avoidFirst c0 r4).drop 516).take 55) [c0] (avoidFirst c0 r4) = true := by decide +kernel
theorem row0 : Cover [c0] (avoidFirst c0 r4) (avoidFirst c0 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 0 516 slice0x0
  apply Batch.Wide.rectangle (avoidFirst c0 r4) 516 55 slice0x516
  exact Batch.rectLast (by decide +kernel)
theorem slice1x0 : Batch.screen true 387 10 10 (((avoidFirst c1 r4).drop 0).take 512) [c1] (avoidFirst c1 r4) = true := by decide +kernel
theorem slice1x512 : Batch.screen true 387 10 10 (((avoidFirst c1 r4).drop 512).take 64) [c1] (avoidFirst c1 r4) = true := by decide +kernel
theorem row1 : Cover [c1] (avoidFirst c1 r4) (avoidFirst c1 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c1 r4) 0 512 slice1x0
  apply Batch.Wide.rectangle (avoidFirst c1 r4) 512 64 slice1x512
  exact Batch.rectLast (by decide +kernel)
theorem slice2x0 : Batch.screen true 387 10 10 (((avoidFirst c2 r4).drop 0).take 515) [c2] (avoidFirst c2 r4) = true := by decide +kernel
theorem slice2x515 : Batch.screen true 387 10 10 (((avoidFirst c2 r4).drop 515).take 57) [c2] (avoidFirst c2 r4) = true := by decide +kernel
theorem row2 : Cover [c2] (avoidFirst c2 r4) (avoidFirst c2 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c2 r4) 0 515 slice2x0
  apply Batch.Wide.rectangle (avoidFirst c2 r4) 515 57 slice2x515
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544007
