module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch32 : List ℕ × List (List ℕ) := ([20, 66, 136, 288],[[33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 144, 258], [33, 72, 130, 260], [33, 72, 132, 258], [33, 72, 132, 272], [33, 80, 132, 258], [36, 65, 130, 264], [36, 65, 130, 272], [36, 65, 144, 258], [36, 65, 144, 264], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 130, 257]])
theorem half32 : patch32.2.all (fun u => Twin.verify W shorts 1 (patch32.1,u)) = true := by
  decide +kernel
def patch33 : List ℕ × List (List ℕ) := ([20, 66, 136, 288],[[36, 72, 130, 272], [36, 72, 144, 257], [36, 72, 144, 258], [36, 80, 129, 258], [36, 80, 129, 264], [36, 80, 130, 257], [36, 80, 130, 264]])
theorem half33 : patch33.2.all (fun u => Twin.verify W shorts 1 (patch33.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
