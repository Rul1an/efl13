module
public import EFL13.M33Three.QuadNineShift567Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch16 : List ℕ × List (List ℕ) := ([33, 66, 136, 260],[[34, 68, 144, 264], [34, 72, 132, 272], [34, 80, 132, 264], [36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264], [40, 68, 130, 272], [40, 68, 144, 258], [40, 80, 132, 258], [48, 68, 130, 264], [48, 72, 132, 258]])
theorem half16 : patch16.2.all (fun u => Twin.verify W shorts 1 (patch16.1,u)) = true := by
  decide +kernel
def patch17 : List ℕ × List (List ℕ) := ([34, 68, 136, 257],[[36, 66, 144, 264], [36, 72, 130, 272], [36, 72, 144, 258], [36, 80, 130, 264], [40, 80, 130, 260], [40, 80, 132, 258]])
theorem half17 : patch17.2.all (fun u => Twin.verify W shorts 1 (patch17.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X567
