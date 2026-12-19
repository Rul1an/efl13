module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch12 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[33, 68, 144, 258], [33, 68, 144, 264], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 258], [33, 72, 132, 272], [33, 72, 144, 258], [33, 72, 144, 260], [34, 68, 129, 264], [34, 68, 129, 272], [34, 68, 136, 257], [34, 68, 136, 272], [34, 68, 144, 257], [34, 68, 144, 264]])
theorem half12 : patch12.2.all (fun u => Twin.verify W shorts 1 (patch12.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
