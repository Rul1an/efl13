module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch12 : List ℕ × List (List ℕ) := ([12, 48, 66, 384],[[18, 36, 136, 320], [18, 65, 132, 264], [18, 65, 132, 288], [18, 65, 136, 288], [18, 68, 129, 264], [18, 68, 129, 288], [18, 68, 136, 288], [18, 72, 129, 260], [18, 72, 129, 288], [18, 72, 132, 288], [18, 96, 129, 260], [18, 96, 129, 264], [18, 96, 132, 264], [20, 33, 72, 130]])
theorem half12 : patch12.2.all (fun u => Twin.verify W shorts 1 (patch12.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
