module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P208
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [1345, 1352, 1360, 1376, 1409, 1416, 1424, 1440, 1472, 1560, 1576, 1584, 1608, 1616, 1632, 1672]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P208
