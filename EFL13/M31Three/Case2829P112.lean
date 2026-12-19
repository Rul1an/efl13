module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P112
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [402, 404, 408, 417, 418, 420, 424, 432, 449, 450, 452, 456, 464, 480, 526, 534]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P112
