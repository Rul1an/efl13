module
public import EFL13.M33Three.ReciprocalScanX4555010B00
public import EFL13.M33Three.ReciprocalScanX4555010B01
public import EFL13.M33Three.ReciprocalScanX4555010B02
public import EFL13.M33Three.ReciprocalScanX4555010B03
public import EFL13.M33Three.ReciprocalScanX4555010B04
public import EFL13.M33Three.ReciprocalScanX4555010B05
public import EFL13.M33Three.ReciprocalScanX4555010B06
public import EFL13.M33Three.ReciprocalScanX4555010B07
public import EFL13.M33Three.ReciprocalScanX4555010B08
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555010
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem verified : Entry roots 5 5 5 := by
  apply via painted
  rw [index5]
  change Cover (r5.drop 0) (r5.drop 0) r5
  apply Batch.extend r5 0 10 block0
  apply Batch.extend r5 10 10 block1
  apply Batch.extend r5 20 10 block2
  apply Batch.extend r5 30 11 block3
  apply Batch.extend r5 41 14 block4
  apply Batch.extend r5 55 14 block5
  apply Batch.extend r5 69 19 block6
  apply Batch.extend r5 88 23 block7
  apply Batch.extend r5 111 69 block8
  exact Batch.last (by decide +kernel)
end EFL13M33Three.QuadNine.Walk10.X4555010
