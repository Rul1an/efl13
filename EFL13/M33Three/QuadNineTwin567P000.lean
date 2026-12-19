module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch0 : List ℕ × List (List ℕ) := ([10, 20, 33, 320],[[12, 34, 80, 384], [12, 66, 144, 288], [34, 68, 136, 272], [34, 68, 144, 264], [34, 72, 132, 272], [34, 72, 144, 260], [34, 80, 132, 264], [34, 80, 136, 260]])
theorem half0 : patch0.2.all (fun u => Twin.verify W shorts 1 (patch0.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
