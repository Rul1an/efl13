module
public import EFL13.M33Three.ReciprocalPoolScanX6553049B00
public import EFL13.M33Three.ReciprocalPoolScanX6553049B01
public import EFL13.M33Three.ReciprocalPoolScanX6553049B02
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553049
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 15 block0
  apply Batch.extend r5 15 22 block1
  apply Batch.extend r5 37 21 block2
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553049
