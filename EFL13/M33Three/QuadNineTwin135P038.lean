module
public import EFL13.M33Three.QuadNineShift135Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch38 : List ℕ × List (List ℕ) := ([36, 65, 136, 272],[[48, 66, 132, 264], [48, 68, 130, 264], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half38 : patch38.2.all (fun u => Twin.verify W shorts 1 (patch38.1,u)) = true := by
  decide +kernel
def patch39 : List ℕ × List (List ℕ) := ([36, 66, 136, 272],[[48, 68, 130, 264], [48, 72, 130, 260], [48, 72, 132, 258]])
theorem half39 : patch39.2.all (fun u => Twin.verify W shorts 1 (patch39.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X135
