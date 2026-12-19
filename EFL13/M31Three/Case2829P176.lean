module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P176
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [898, 900, 904, 912, 928, 960, 1049, 1065, 1073, 1080, 1097, 1105, 1112, 1121, 1128, 1136]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P176
