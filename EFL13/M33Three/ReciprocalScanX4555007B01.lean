module
public import EFL13.M33Three.ReciprocalR5X4555007
public import EFL13.M33Three.ReciprocalScan
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555007
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem block1 : Batch.scan 10 8 r5 16 (r5.drop 16) = true := by decide +kernel
end EFL13M33Three.QuadNine.Walk10.X4555007
