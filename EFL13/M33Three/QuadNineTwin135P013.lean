module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch13 : List ℕ × List (List ℕ) := ([12, 48, 66, 384],[[20, 33, 130, 264], [20, 33, 130, 320], [20, 33, 136, 320], [20, 65, 130, 264], [20, 65, 130, 288], [20, 65, 136, 288], [20, 72, 129, 258], [20, 72, 129, 288], [20, 72, 130, 288], [20, 96, 129, 258], [20, 96, 129, 264], [20, 96, 130, 264], [33, 68, 130, 264], [33, 68, 130, 272]])
theorem half13 : patch13.2.all (fun u => Twin.verify W shorts 1 (patch13.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
