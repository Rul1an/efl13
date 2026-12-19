module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell9 : grid shortRows ([10, 36, 80, 384],[12, 96, 130, 272]) = true := by decide +kernel
theorem cell10 : grid shortRows ([10, 36, 80, 384],[20, 34, 136, 320]) = true := by decide +kernel
theorem cell11 : grid shortRows ([10, 36, 80, 384],[20, 40, 130, 320]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
