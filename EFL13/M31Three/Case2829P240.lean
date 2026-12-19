module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P240
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [2152, 2160, 2185, 2193, 2200, 2209, 2216, 2224, 2241, 2248, 2256, 2272, 2313, 2321, 2328, 2337]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P240
