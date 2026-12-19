module
public import EFL13.M31Three.Models
@[expose] public section
namespace EFLM31Three.Cores04
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Models
theorem c0 : Root atlas [6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c1 : Root atlas [7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c2 : Root atlas [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem covers : ∀ ds ∈ coreDegrees 4, Root atlas ds := by
  have eq : coreDegrees 4 = [[6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
  rw [eq]
  apply mem_every
  exact ⟨c0,c1,c2,True.intro⟩
end EFLM31Three.Cores04
