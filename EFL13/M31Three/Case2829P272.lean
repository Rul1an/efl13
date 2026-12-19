module
public import EFL13.M31Three.Case2829
@[expose] public section
namespace EFLM31Three.Case2829P272
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case2829
def sources : List Nat := [2656, 2696, 2704, 2720, 2752, 2824, 2832, 2848, 2880, 2944, 4193, 4257, 4289, 4320, 4385, 4417]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case2829P272
