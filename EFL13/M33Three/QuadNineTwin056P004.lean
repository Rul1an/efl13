module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch4 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[34, 68, 136, 272], [34, 68, 144, 264], [34, 72, 129, 260], [34, 72, 129, 272], [34, 72, 132, 272], [34, 72, 144, 260], [34, 80, 129, 260]])
theorem half4 : patch4.2.all (fun u => Twin.verify W shorts 2 (patch4.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
