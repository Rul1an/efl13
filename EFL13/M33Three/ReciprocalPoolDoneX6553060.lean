module
public import EFL13.M33Three.ReciprocalPoolScanX6553060B00
public import EFL13.M33Three.ReciprocalPoolScanX6553060B01
public import EFL13.M33Three.ReciprocalPoolScanX6553060B02
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553060
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 13 block0
  apply Batch.extend r5 13 24 block1
  apply Batch.extend r5 37 21 block2
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553060
