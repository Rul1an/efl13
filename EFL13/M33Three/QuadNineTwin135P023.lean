module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch23 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[20, 65, 160, 258], [20, 65, 160, 264], [20, 72, 129, 258], [20, 72, 130, 257], [20, 72, 160, 257], [20, 72, 160, 258], [20, 96, 129, 258], [20, 96, 129, 264], [20, 96, 130, 257], [20, 96, 130, 264], [20, 96, 136, 257], [20, 96, 136, 258], [33, 68, 130, 264], [33, 68, 130, 272]])
theorem half23 : patch23.2.all (fun u => Twin.verify W shorts 1 (patch23.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
