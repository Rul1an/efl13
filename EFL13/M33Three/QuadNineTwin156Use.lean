module
public import EFL13.M33Three.QuadNineTwinAssemble
public import EFL13.M33Three.QuadNineTwin156Fields
public import EFL13.M33Three.QuadNineTwin156Way
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
open Cells
set_option maxHeartbeats 16000000
set_option maxRecDepth 16384
theorem samePatches : lanes = patches := by apply eq_of_beq; decide +kernel
theorem paired : Supply4433 shape := by
  apply Twin.assemble4433 (cap := 1) (W := W) shape_ok sizes sound _ travel (by decide +kernel)
  rw [samePatches]
  exact patches_ok
end EFL13M33Three.QuadNine.Stripe3.Two.Next.X156
