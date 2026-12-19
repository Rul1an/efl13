module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch0 : List ℕ × List (List ℕ) := ([10, 20, 129, 288],[[12, 18, 160, 257], [12, 18, 160, 320], [12, 18, 192, 257], [12, 34, 80, 257], [12, 34, 80, 384], [12, 34, 144, 257], [12, 34, 144, 320], [12, 34, 192, 257], [12, 34, 192, 272], [12, 66, 144, 257]])
theorem half0 : patch0.2.all (fun u => Twin.verify W shorts 2 (patch0.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
