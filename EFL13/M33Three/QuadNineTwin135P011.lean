module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch11 : List ℕ × List (List ℕ) := ([12, 48, 65, 384],[[18, 36, 136, 320], [18, 68, 136, 288], [18, 72, 160, 260], [18, 96, 132, 264], [20, 66, 136, 288], [20, 72, 130, 288], [20, 96, 130, 264], [36, 66, 136, 272], [36, 72, 130, 272], [36, 80, 130, 264]])
theorem half11 : patch11.2.all (fun u => Twin.verify W shorts 1 (patch11.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
