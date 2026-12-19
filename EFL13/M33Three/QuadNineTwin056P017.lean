module
public import EFL13.M33Three.QuadNineShift056Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch17 : List ℕ × List (List ℕ) := ([10, 36, 144, 320],[[18, 68, 160, 264], [20, 40, 192, 258], [20, 66, 136, 288], [20, 66, 160, 264], [20, 72, 130, 288], [20, 72, 160, 258]])
theorem half17 : patch17.2.all (fun u => Twin.verify W shorts 2 (patch17.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X056
