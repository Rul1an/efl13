module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch27 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[40, 68, 129, 258], [40, 68, 129, 272], [40, 68, 130, 272], [48, 65, 130, 260], [48, 65, 130, 264], [48, 65, 132, 264], [48, 68, 129, 258], [48, 68, 129, 264], [48, 68, 130, 264], [48, 72, 129, 258], [48, 72, 129, 260], [48, 72, 130, 260]])
theorem half27 : patch27.2.all (fun u => Twin.verify W shorts 1 (patch27.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
