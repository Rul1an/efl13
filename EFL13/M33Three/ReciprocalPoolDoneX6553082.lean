module
public import EFL13.M33Three.ReciprocalPoolScanX6553082B00
public import EFL13.M33Three.ReciprocalPoolScanX6553082B01
public import EFL13.M33Three.ReciprocalPoolScanX6553082B02
public import EFL13.M33Three.ReciprocalPoolScanX6553082B03
public import EFL13.M33Three.ReciprocalPoolScanX6553082B04
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X6553082
set_option maxHeartbeats 12800000
set_option maxRecDepth 32768
theorem verified : Entry roots 5 5 3 := by
  apply Pool.via painted
  rw [index5,index3]
  change Cover (r5.drop 0) (r5.drop 0) r3
  apply Batch.extend r5 0 9 block0
  apply Batch.extend r5 9 9 block1
  apply Batch.extend r5 18 9 block2
  apply Batch.extend r5 27 25 block3
  apply Batch.extend r5 52 19 block4
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X6553082
