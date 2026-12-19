module
public import EFL13.M33Three.ReciprocalScanX4555002B00
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555002
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 96 block0
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555002
