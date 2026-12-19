module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch3 : List ℕ × List (List ℕ) := ([10, 33, 68, 272],[[12, 34, 80, 384], [12, 34, 144, 320], [12, 48, 66, 384], [12, 48, 130, 320], [12, 66, 144, 288], [12, 80, 130, 288], [18, 36, 72, 384], [18, 36, 136, 320], [18, 40, 132, 320], [18, 72, 132, 288], [20, 34, 72, 384], [20, 34, 136, 320], [20, 40, 66, 384], [20, 40, 130, 320]])
theorem half3 : patch3.2.all (fun u => Twin.verify W shorts 1 (patch3.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
