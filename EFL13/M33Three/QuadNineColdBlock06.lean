module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell6 : grid shortRows ([10, 36, 80, 384],[12, 34, 144, 320]) = true := by decide +kernel
theorem cell7 : grid shortRows ([10, 36, 80, 384],[12, 48, 130, 320]) = true := by decide +kernel
theorem cell8 : grid shortRows ([10, 36, 80, 384],[12, 66, 144, 288]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
