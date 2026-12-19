module
public import EFL13.M31Three.Models
@[expose] public section
namespace EFLM31Three.Cores05
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Models
theorem c0 : Root atlas [6, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c1 : Root atlas [7, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c2 : Root atlas [8, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c3 : Root atlas [9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c4 : Root atlas [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem covers : ∀ ds ∈ coreDegrees 5, Root atlas ds := by
  have eq : coreDegrees 5 = [[6, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [7, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
  rw [eq]
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,True.intro⟩
end EFLM31Three.Cores05
