module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch59 : List ℕ × List (List ℕ) := ([12, 48, 130, 320],[[36, 65, 136, 258], [36, 65, 136, 272], [36, 65, 144, 258], [36, 65, 144, 264], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 144, 257], [36, 72, 144, 258], [36, 80, 129, 258], [36, 80, 129, 264], [36, 80, 136, 257], [36, 80, 136, 258], [40, 65, 132, 258], [40, 65, 132, 272]])
theorem half59 : patch59.2.all (fun u => Twin.verify W shorts 1 (patch59.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
