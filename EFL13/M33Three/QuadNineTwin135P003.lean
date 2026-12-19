module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch3 : List ℕ × List (List ℕ) := ([12, 18, 96, 384],[[20, 33, 66, 136], [20, 33, 130, 264], [20, 33, 130, 320], [20, 65, 130, 264], [20, 65, 130, 288], [20, 66, 129, 264], [20, 66, 129, 288], [20, 66, 136, 288], [33, 66, 132, 264], [33, 66, 132, 272], [33, 66, 136, 272], [33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 136, 272]])
theorem half3 : patch3.2.all (fun u => Twin.verify W shorts 1 (patch3.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
