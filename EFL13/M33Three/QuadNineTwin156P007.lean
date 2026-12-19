module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch7 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[18, 36, 192, 264], [18, 40, 129, 260], [18, 40, 132, 257], [18, 40, 192, 257], [18, 40, 192, 260], [33, 68, 130, 264], [33, 68, 130, 272], [33, 68, 136, 258], [33, 68, 136, 272], [33, 68, 144, 258], [33, 68, 144, 264], [33, 72, 130, 260], [33, 72, 130, 272], [33, 72, 132, 258]])
theorem half7 : patch7.2.all (fun u => Twin.verify W shorts 1 (patch7.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
