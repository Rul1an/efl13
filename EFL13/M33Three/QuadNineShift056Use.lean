module
public import EFL13.M33Three.QuadNineNextAssemble
public import EFL13.M33Three.QuadNineShift056All
public import EFL13.M33Three.QuadNineShift056Route
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem covered : Supply shape :=
  assemble shape_ok sizes sound route boardOK (by decide +kernel) (by decide +kernel)
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
