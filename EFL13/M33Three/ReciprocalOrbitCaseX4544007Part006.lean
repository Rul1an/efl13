module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544007Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544007
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice6x0 : Batch.screen true 387 10 10 (((avoidFirst c6 r4).drop 0).take 511) [c6] (avoidFirst c6 r4) = true := by decide +kernel
theorem slice6x511 : Batch.screen true 387 10 10 (((avoidFirst c6 r4).drop 511).take 66) [c6] (avoidFirst c6 r4) = true := by decide +kernel
theorem row6 : Cover [c6] (avoidFirst c6 r4) (avoidFirst c6 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c6 r4) 0 511 slice6x0
  apply Batch.Wide.rectangle (avoidFirst c6 r4) 511 66 slice6x511
  exact Batch.rectLast (by decide +kernel)
theorem slice7x0 : Batch.screen true 387 10 10 (((avoidFirst c7 r4).drop 0).take 513) [c7] (avoidFirst c7 r4) = true := by decide +kernel
theorem slice7x513 : Batch.screen true 387 10 10 (((avoidFirst c7 r4).drop 513).take 62) [c7] (avoidFirst c7 r4) = true := by decide +kernel
theorem row7 : Cover [c7] (avoidFirst c7 r4) (avoidFirst c7 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c7 r4) 0 513 slice7x0
  apply Batch.Wide.rectangle (avoidFirst c7 r4) 513 62 slice7x513
  exact Batch.rectLast (by decide +kernel)
theorem slice8x0 : Batch.screen true 387 10 10 (((avoidFirst c8 r4).drop 0).take 487) [c8] (avoidFirst c8 r4) = true := by decide +kernel
theorem slice8x487 : Batch.screen true 387 10 10 (((avoidFirst c8 r4).drop 487).take 118) [c8] (avoidFirst c8 r4) = true := by decide +kernel
theorem row8 : Cover [c8] (avoidFirst c8 r4) (avoidFirst c8 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c8 r4) 0 487 slice8x0
  apply Batch.Wide.rectangle (avoidFirst c8 r4) 487 118 slice8x487
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544007
