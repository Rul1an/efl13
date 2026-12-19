module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch8 : List ℕ × List (List ℕ) := ([10, 36, 80, 384],[[12, 34, 129, 272], [12, 34, 144, 320], [12, 48, 129, 258], [12, 48, 130, 320], [12, 66, 129, 272], [12, 66, 129, 288], [12, 66, 144, 288]])
theorem half8 : patch8.2.all (fun u => Twin.verify W shorts 2 (patch8.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
