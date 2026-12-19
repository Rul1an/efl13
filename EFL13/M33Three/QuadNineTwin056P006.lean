module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch6 : List ℕ × List (List ℕ) := ([10, 36, 80, 129],[[12, 34, 144, 257], [12, 34, 144, 320], [12, 48, 66, 257], [12, 48, 66, 384], [12, 48, 130, 257], [12, 48, 130, 320], [12, 66, 144, 257], [12, 66, 144, 288], [12, 66, 160, 257], [12, 66, 160, 272], [20, 40, 66, 257]])
theorem half6 : patch6.2.all (fun u => Twin.verify W shorts 2 (patch6.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
