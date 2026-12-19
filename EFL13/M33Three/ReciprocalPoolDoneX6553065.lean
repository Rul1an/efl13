module
public import EFL13.M33Three.ReciprocalPoolScanX6553065B00
public import EFL13.M33Three.ReciprocalPoolScanX6553065B01
public import EFL13.M33Three.ReciprocalPoolScanX6553065B02
public import EFL13.M33Three.ReciprocalPoolScanX6553065B03
public import EFL13.M33Three.ReciprocalPoolScanX6553065B04
public import EFL13.M33Three.ReciprocalPoolScanX6553065B05
public import EFL13.M33Three.ReciprocalPoolScanX6553065B06
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553065
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 6 block0
  apply Batch.extend r5 6 6 block1
  apply Batch.extend r5 12 6 block2
  apply Batch.extend r5 18 9 block3
  apply Batch.extend r5 27 9 block4
  apply Batch.extend r5 36 16 block5
  apply Batch.extend r5 52 32 block6
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553065
