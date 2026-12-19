module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch12 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[18, 68, 160, 257], [18, 68, 160, 264], [18, 72, 132, 288], [18, 72, 160, 257], [18, 72, 160, 260], [20, 34, 136, 257], [20, 34, 136, 320], [20, 34, 192, 264], [20, 40, 130, 257]])
theorem half12 : patch12.2.all (fun u => Twin.verify W shorts 2 (patch12.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
