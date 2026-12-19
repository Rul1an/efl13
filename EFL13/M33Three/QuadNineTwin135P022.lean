module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch22 : List ℕ × List (List ℕ) := ([12, 66, 144, 288],[[18, 68, 160, 264], [18, 72, 160, 260], [18, 96, 132, 264], [20, 33, 72, 130], [20, 33, 72, 258], [20, 33, 72, 384], [20, 33, 130, 264], [20, 33, 130, 320], [20, 33, 136, 258], [20, 33, 136, 320], [20, 33, 192, 258], [20, 33, 192, 264], [20, 65, 130, 264], [20, 65, 136, 258]])
theorem half22 : patch22.2.all (fun u => Twin.verify W shorts 1 (patch22.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
