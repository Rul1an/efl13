module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P176
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [1728, 1824, 1856, 1920, 2083, 2115, 2145, 2146, 2179, 2209, 2210, 2241, 2242, 2272, 2338, 2370]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P176
