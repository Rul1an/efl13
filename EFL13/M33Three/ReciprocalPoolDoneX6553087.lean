module
public import EFL13.M33Three.ReciprocalPoolScanX6553087B00
public import EFL13.M33Three.ReciprocalPoolScanX6553087B01
public import EFL13.M33Three.ReciprocalPoolScanX6553087B02
public import EFL13.M33Three.ReciprocalPoolScanX6553087B03
public import EFL13.M33Three.ReciprocalPoolScanX6553087B04
public import EFL13.M33Three.ReciprocalPoolScanX6553087B05
public import EFL13.M33Three.ReciprocalPoolScanX6553087B06
public import EFL13.M33Three.ReciprocalPoolScanX6553087B07
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553087
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 5 block0
  apply Batch.extend r5 5 6 block1
  apply Batch.extend r5 11 7 block2
  apply Batch.extend r5 18 7 block3
  apply Batch.extend r5 25 7 block4
  apply Batch.extend r5 32 12 block5
  apply Batch.extend r5 44 19 block6
  apply Batch.extend r5 63 25 block7
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553087
