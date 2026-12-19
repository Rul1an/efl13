module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P224
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [1680, 1696, 1728, 1800, 1808, 1824, 1856, 1920, 2073, 2089, 2097, 2104, 2121, 2129, 2136, 2145]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P224
