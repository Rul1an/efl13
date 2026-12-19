module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch48 : List ℕ × List (List ℕ) := ([10, 48, 132, 320],[[33, 72, 144, 260], [33, 80, 130, 260], [33, 80, 130, 264], [33, 80, 136, 258], [33, 80, 136, 260], [36, 65, 130, 264], [36, 65, 130, 272], [36, 65, 136, 258], [36, 65, 136, 272], [36, 65, 144, 258], [36, 65, 144, 264], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 130, 257]])
theorem half48 : patch48.2.all (fun u => Twin.verify W shorts 1 (patch48.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
