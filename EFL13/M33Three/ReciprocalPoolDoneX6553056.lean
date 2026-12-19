module
public import EFL13.M33Three.ReciprocalPoolScanX6553056B00
public import EFL13.M33Three.ReciprocalPoolScanX6553056B01
public import EFL13.M33Three.ReciprocalPoolScanX6553056B02
public import EFL13.M33Three.ReciprocalPoolScanX6553056B03
public import EFL13.M33Three.ReciprocalPoolScanX6553056B04
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553056
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 7 block0
  apply Batch.extend r5 7 8 block1
  apply Batch.extend r5 15 8 block2
  apply Batch.extend r5 23 13 block3
  apply Batch.extend r5 36 42 block4
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553056
