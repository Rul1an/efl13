module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch25 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[36, 65, 136, 258], [36, 65, 136, 272], [36, 72, 129, 258], [36, 72, 129, 272], [36, 72, 130, 257], [36, 72, 130, 272], [36, 80, 129, 258], [36, 80, 129, 264], [36, 80, 130, 257], [36, 80, 130, 264], [36, 80, 136, 257], [36, 80, 136, 258], [48, 65, 130, 260], [48, 65, 130, 264]])
theorem half25 : patch25.2.all (fun u => Twin.verify W shorts 1 (patch25.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
