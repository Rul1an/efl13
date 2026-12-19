module
public import EFL13.M33Three.QuadNineShift156Data
public import EFL13.M33Three.QuadNineTwinHalf
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
def patch68 : List ℕ × List (List ℕ) := ([36, 72, 130, 272],[[40, 68, 144, 258], [40, 80, 129, 258], [40, 80, 129, 260], [40, 80, 132, 257], [40, 80, 132, 258], [48, 68, 136, 258]])
theorem half68 : patch68.2.all (fun u => Twin.verify W shorts 1 (patch68.1,u)) = true := by
  decide +kernel
def patch69 : List ℕ × List (List ℕ) := ([40, 80, 129, 258],[[48, 72, 130, 260]])
theorem half69 : patch69.2.all (fun u => Twin.verify W shorts 1 (patch69.1,u)) = true := by
  decide +kernel
def patch70 : List ℕ × List (List ℕ) := ([40, 80, 129, 260],[[48, 72, 132, 258]])
theorem half70 : patch70.2.all (fun u => Twin.verify W shorts 1 (patch70.1,u)) = true := by
  decide +kernel
def patch71 : List ℕ × List (List ℕ) := ([40, 80, 130, 260],[[48, 72, 132, 258]])
theorem half71 : patch71.2.all (fun u => Twin.verify W shorts 1 (patch71.1,u)) = true := by
  decide +kernel
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
