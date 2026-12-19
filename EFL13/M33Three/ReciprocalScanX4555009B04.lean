module
public import EFL13.M33Three.ReciprocalR5X4555009
public import EFL13.M33Three.ReciprocalScan
@[expose] public section
namespace EFL13M33Three.QuadNine.Walk10.X4555009
set_option maxHeartbeats 12800000
set_option maxRecDepth 16384
theorem block4 : Batch.scan 10 8 r5 17 (r5.drop 50) = true := by decide +kernel
end EFL13M33Three.QuadNine.Walk10.X4555009
