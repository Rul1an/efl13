module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544005Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544005
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice4x0 : Batch.screen true 378 10 10 (((avoidFirst c4 r4).drop 0).take 437) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem slice4x437 : Batch.screen true 378 10 10 (((avoidFirst c4 r4).drop 437).take 237) [c4] (avoidFirst c4 r4) = true := by decide +kernel
theorem row4 : Cover [c4] (avoidFirst c4 r4) (avoidFirst c4 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 0 437 slice4x0
  apply Batch.Wide.rectangle (avoidFirst c4 r4) 437 237 slice4x437
  exact Batch.rectLast (by decide +kernel)
theorem slice5x0 : Batch.screen true 378 10 10 (((avoidFirst c5 r4).drop 0).take 445) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem slice5x445 : Batch.screen true 378 10 10 (((avoidFirst c5 r4).drop 445).take 217) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem row5 : Cover [c5] (avoidFirst c5 r4) (avoidFirst c5 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 0 445 slice5x0
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 445 217 slice5x445
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544005
