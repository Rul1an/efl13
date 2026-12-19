module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P192
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [1161, 1169, 1176, 1185, 1192, 1200, 1217, 1224, 1232, 1248, 1289, 1297, 1304, 1313, 1320, 1328]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P192
