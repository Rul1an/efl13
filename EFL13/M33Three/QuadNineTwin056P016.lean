module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch16 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[12, 34, 192, 272], [12, 48, 192, 258], [12, 66, 160, 272], [12, 80, 130, 288], [12, 80, 160, 258], [18, 68, 136, 288]])
theorem half16 : patch16.2.all (fun u => Twin.verify W shorts 2 (patch16.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
