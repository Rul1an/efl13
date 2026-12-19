module
public import EFL13.M31Three.Models
@[expose] public section
namespace EFLM31Three.Cores00
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Models
theorem c0 : Root atlas [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [key0] (by decide +kernel) (by decide +kernel)
theorem covers : ∀ ds ∈ coreDegrees 0, Root atlas ds := by
  have eq : coreDegrees 0 = [[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
  rw [eq]
  apply mem_every
  exact ⟨c0,True.intro⟩
end EFLM31Three.Cores00
