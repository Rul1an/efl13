module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch6 : List ℕ × List (List ℕ) := ([10, 20, 160, 320],[[18, 33, 68, 384], [18, 33, 72, 132], [18, 33, 72, 260], [18, 33, 72, 384], [18, 33, 132, 264], [18, 33, 136, 260], [18, 33, 192, 260], [18, 33, 192, 264], [18, 36, 72, 129], [18, 36, 72, 257], [18, 36, 72, 384], [18, 36, 129, 264], [18, 36, 136, 257], [18, 36, 192, 257]])
theorem half6 : patch6.2.all (fun u => Twin.verify W shorts 1 (patch6.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
