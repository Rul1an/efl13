module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P208
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [3137, 3138, 3168, 3201, 3202, 3232, 3264, 3330, 3360, 3392, 3456, 3585, 3616, 3648, 3712, 3840]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P208
