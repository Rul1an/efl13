module
public import EFL13.M33Three.QuadNineColdGrid
public import EFL13.M33Three.QuadNineColdShort
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem cell27 : grid shortRows ([34, 68, 136, 272],[36, 72, 144, 258]) = true := by decide +kernel
theorem cell28 : grid shortRows ([34, 68, 136, 272],[40, 80, 130, 260]) = true := by decide +kernel
theorem cell29 : grid shortRows ([34, 68, 136, 272],[40, 80, 132, 258]) = true := by decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two
