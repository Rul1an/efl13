module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch11 : List ℕ × List (List ℕ) := ([10, 36, 129, 272],[[12, 80, 130, 257], [12, 80, 130, 288], [12, 80, 160, 257], [12, 80, 160, 258], [18, 40, 132, 320], [18, 40, 192, 257], [18, 40, 192, 260], [18, 68, 136, 257], [18, 68, 136, 288]])
theorem half11 : patch11.2.all (fun u => Twin.verify W shorts 2 (patch11.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
