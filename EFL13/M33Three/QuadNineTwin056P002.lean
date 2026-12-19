module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch2 : List ℕ × List (List ℕ) := ([10, 20, 129, 288],[[34, 72, 144, 260], [34, 80, 132, 257], [34, 80, 132, 264], [34, 80, 136, 257], [34, 80, 136, 260]])
theorem half2 : patch2.2.all (fun u => Twin.verify W shorts 2 (patch2.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
