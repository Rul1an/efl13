module
public import EFL13.M31Three.Models
@[expose] public section
namespace EFLM31Three.Cores07
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Models
theorem c0 : Root atlas [4, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [key2] (by decide +kernel) (by decide +kernel)
theorem c1 : Root atlas [6, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c2 : Root atlas [6, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c3 : Root atlas [6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c4 : Root atlas [7, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := finite_root [key3] (by decide +kernel) (by decide +kernel)
theorem c5 : Root atlas [7, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c6 : Root atlas [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c7 : Root atlas [8, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c8 : Root atlas [8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c9 : Root atlas [9, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c10 : Root atlas [10, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c11 : Root atlas [11, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c12 : Root atlas [12, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem covers : ∀ ds ∈ coreDegrees 7, Root atlas ds := by
  have eq : coreDegrees 7 = [[4, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [6, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [6, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [7, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [8, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [10, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [11, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [12, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
  rw [eq]
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,True.intro⟩
end EFLM31Three.Cores07
