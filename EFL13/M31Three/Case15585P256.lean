module
public import EFL13.M31Three.Case15585
@[expose] public section
namespace EFLM31Three.Case15585P256
open EFLM29Three.Geometry EFLM30Mixed EFL13Geometry EFLRestColours
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Case15585
def sources : List Nat := [4656, 4673, 4688, 4704, 4737, 4752, 4768, 4800, 4880, 4896, 4928, 4992]
def cases : List (Nat × Nat × Nat) := []
theorem census : EFLM29Three.Check.part o f sources qs = cases := by decide +kernel
theorem solved : ∀ t ∈ EFLM29Three.Check.part o f sources qs, Sol (es ++ triple t) := by
  rw [census]
  unfold cases
  simp
end EFLM31Three.Case15585P256
