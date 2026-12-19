module
public import EFL13.M33Three.ReciprocalPoolScanX6553063B00
public import EFL13.M33Three.ReciprocalPoolScanX6553063B01
public import EFL13.M33Three.ReciprocalPoolScanX6553063B02
public import EFL13.M33Three.ReciprocalPoolScanX6553063B03
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553063
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 10 block0
  apply Batch.extend r5 10 9 block1
  apply Batch.extend r5 19 18 block2
  apply Batch.extend r5 37 31 block3
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553063
