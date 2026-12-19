module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P192
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [2400, 2434, 2464, 2496, 2593, 2625, 2656, 2689, 2720, 2752, 2848, 2880, 2944, 3075, 3105, 3106]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P192
