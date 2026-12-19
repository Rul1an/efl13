module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch13 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[20, 40, 130, 320], [20, 40, 192, 257], [20, 40, 192, 258], [20, 66, 136, 257], [20, 66, 136, 288], [20, 66, 160, 257], [20, 66, 160, 264], [20, 72, 130, 257], [20, 72, 130, 288]])
theorem half13 : patch13.2.all (fun u => Twin.verify W shorts 2 (patch13.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
