module
public import EFL13.M33Three.ReciprocalScanX4555009B00
public import EFL13.M33Three.ReciprocalScanX4555009B01
public import EFL13.M33Three.ReciprocalScanX4555009B02
public import EFL13.M33Three.ReciprocalScanX4555009B03
public import EFL13.M33Three.ReciprocalScanX4555009B04
public import EFL13.M33Three.ReciprocalScanX4555009B05
public import EFL13.M33Three.ReciprocalScanX4555009B06
public import EFL13.M33Three.ReciprocalScanX4555009B07
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555009
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 14 block0
  apply Batch.extend r5 14 12 block1
  apply Batch.extend r5 26 12 block2
  apply Batch.extend r5 38 12 block3
  apply Batch.extend r5 50 17 block4
  apply Batch.extend r5 67 20 block5
  apply Batch.extend r5 87 34 block6
  apply Batch.extend r5 121 52 block7
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555009
