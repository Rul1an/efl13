module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch18 : List ℕ × List (List ℕ) := ([34, 68, 136, 272],[[36, 66, 144, 264], [36, 72, 144, 258], [36, 80, 130, 264], [40, 80, 130, 260], [40, 80, 132, 258]])
theorem half18 : patch18.2.all (fun u => Twin.verify W shorts 1 (patch18.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
