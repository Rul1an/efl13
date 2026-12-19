module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P256
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [2344, 2352, 2369, 2376, 2384, 2400, 2433, 2440, 2448, 2464, 2496, 2584, 2600, 2608, 2632, 2640]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P256
