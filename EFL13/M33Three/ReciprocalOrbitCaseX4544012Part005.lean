module
public import EFL13.M33Three.ReciprocalOrbitCaseX4544012Data
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.OrbitX4544012
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem slice5x0 : Batch.screen true 393 10 10 (((avoidFirst c5 r4).drop 0).take 402) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem slice5x402 : Batch.screen true 393 10 10 (((avoidFirst c5 r4).drop 402).take 331) [c5] (avoidFirst c5 r4) = true := by decide +kernel
theorem row5 : Cover [c5] (avoidFirst c5 r4) (avoidFirst c5 r4) := by
  apply flipFirst
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 0 402 slice5x0
  apply Batch.Wide.rectangle (avoidFirst c5 r4) 402 331 slice5x402
  exact Batch.rectLast (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.OrbitX4544012
