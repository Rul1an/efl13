module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch14 : List ℕ × List (List ℕ) := ([12, 48, 66, 384],[[33, 68, 136, 272], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 272], [33, 80, 130, 260], [33, 80, 130, 264], [33, 80, 132, 264], [36, 65, 130, 264], [36, 65, 130, 272], [36, 65, 136, 272], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 130, 272], [36, 80, 129, 258]])
theorem half14 : patch14.2.all (fun u => Twin.verify W shorts 1 (patch14.1,u)) = true := by
  decide +kernel
def patch15 : List ℕ × List (List ℕ) := ([12, 48, 66, 384],[[36, 80, 129, 264], [36, 80, 130, 264]])
theorem half15 : patch15.2.all (fun u => Twin.verify W shorts 1 (patch15.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
