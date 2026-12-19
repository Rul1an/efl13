module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch49 : List ℕ × List (List ℕ) := ([10, 48, 132, 320],[[36, 72, 130, 272], [36, 72, 144, 257], [36, 72, 144, 258], [36, 80, 129, 258], [36, 80, 129, 264], [36, 80, 130, 257], [36, 80, 130, 264], [36, 80, 136, 257], [36, 80, 136, 258], [40, 65, 130, 260], [40, 65, 130, 272], [40, 65, 144, 258], [40, 65, 144, 260], [40, 68, 129, 258]])
theorem half49 : patch49.2.all (fun u => Twin.verify W shorts 1 (patch49.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
