module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch4 : List ℕ × List (List ℕ) := ([10, 20, 129, 288],[[36, 80, 130, 264], [36, 80, 136, 258], [40, 68, 130, 272], [40, 68, 144, 258], [40, 80, 130, 260], [40, 80, 132, 258], [48, 68, 130, 264], [48, 68, 136, 258], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half4 : patch4.2.all (fun u => Twin.verify W shorts 1 (patch4.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
