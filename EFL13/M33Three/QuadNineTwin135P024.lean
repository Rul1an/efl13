module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch24 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[33, 68, 136, 258], [33, 68, 136, 272], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 258], [33, 72, 132, 272], [33, 80, 130, 260], [33, 80, 130, 264], [33, 80, 132, 258], [33, 80, 132, 264], [33, 80, 136, 258], [33, 80, 136, 260], [36, 65, 130, 264], [36, 65, 130, 272]])
theorem half24 : patch24.2.all (fun u => Twin.verify W shorts 1 (patch24.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
