module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P160
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [1185, 1186, 1217, 1218, 1248, 1314, 1346, 1376, 1410, 1440, 1472, 1569, 1601, 1632, 1665, 1696]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P160
