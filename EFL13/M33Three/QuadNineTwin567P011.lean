module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch11 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[12, 34, 144, 320], [12, 48, 130, 320], [20, 34, 136, 320], [20, 40, 130, 320], [33, 66, 132, 264], [33, 66, 132, 272], [33, 66, 136, 260], [33, 66, 136, 272], [33, 66, 144, 260], [33, 66, 144, 264], [33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 136, 258], [33, 68, 136, 272]])
theorem half11 : patch11.2.all (fun u => Twin.verify W shorts 1 (patch11.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
