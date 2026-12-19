module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch9 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[20, 40, 129, 258], [20, 40, 130, 320]])
theorem half9 : patch9.2.all (fun u => Twin.verify W shorts 2 (patch9.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
