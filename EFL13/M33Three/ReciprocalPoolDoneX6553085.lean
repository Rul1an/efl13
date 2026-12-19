module
public import EFL13.M33Three.ReciprocalPoolScanX6553085B00
public import EFL13.M33Three.ReciprocalPoolScanX6553085B01
public import EFL13.M33Three.ReciprocalPoolScanX6553085B02
public import EFL13.M33Three.ReciprocalPoolScanX6553085B03
public import EFL13.M33Three.ReciprocalPoolScanX6553085B04
public import EFL13.M33Three.ReciprocalPoolScanX6553085B05
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553085
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 7 block0
  apply Batch.extend r5 7 7 block1
  apply Batch.extend r5 14 10 block2
  apply Batch.extend r5 24 11 block3
  apply Batch.extend r5 35 17 block4
  apply Batch.extend r5 52 26 block5
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553085
