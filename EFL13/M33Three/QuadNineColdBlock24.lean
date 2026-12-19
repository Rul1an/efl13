module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell24 : grid shortRows ([34, 68, 136, 272],[10, 48, 192, 260]) = true := by decide +kernel
theorem cell25 : grid shortRows ([34, 68, 136, 272],[10, 80, 160, 260]) = true := by decide +kernel
theorem cell26 : grid shortRows ([34, 68, 136, 272],[36, 66, 144, 264]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
