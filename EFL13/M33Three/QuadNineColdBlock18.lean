module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell18 : grid shortRows ([34, 68, 136, 272],[10, 20, 96, 384]) = true := by decide +kernel
theorem cell19 : grid shortRows ([34, 68, 136, 272],[10, 20, 160, 320]) = true := by decide +kernel
theorem cell20 : grid shortRows ([34, 68, 136, 272],[10, 20, 192, 288]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
