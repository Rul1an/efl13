module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch7 : List ℕ × List (List ℕ) := ([10, 33, 68, 384],[[34, 80, 136, 260], [36, 66, 136, 272], [36, 66, 144, 264], [36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264], [36, 80, 136, 258], [40, 66, 132, 272], [40, 66, 144, 260], [40, 80, 130, 260], [40, 80, 132, 258], [48, 66, 132, 264], [48, 66, 136, 260], [48, 72, 130, 260]])
theorem half7 : patch7.2.all (fun u => Twin.verify W shorts 1 (patch7.1,u)) = true := by
  decide +kernel
def patch8 : List ℕ × List (List ℕ) := ([10, 33, 68, 384],[[48, 72, 132, 258]])
theorem half8 : patch8.2.all (fun u => Twin.verify W shorts 1 (patch8.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
