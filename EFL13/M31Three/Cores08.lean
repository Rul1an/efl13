module
public import EFL13.M31Three.Models
@[expose] public section
namespace EFLM31Three.Cores08
attribute [local instance 2500] Finset.decidableDforallFinset
open EFLRestColours EFLM36Census EFLM31Three EFLM36Star
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open EFLM31Three.Models
theorem c0 : Root atlas [4, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0] := finite_root [key4] (by decide +kernel) (by decide +kernel)
theorem c1 : Root atlas [4, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c2 : Root atlas [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c3 : Root atlas [6, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c4 : Root atlas [6, 6, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c5 : Root atlas [6, 6, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c6 : Root atlas [6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c7 : Root atlas [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c8 : Root atlas [7, 6, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c9 : Root atlas [7, 6, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c10 : Root atlas [7, 7, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c11 : Root atlas [7, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c12 : Root atlas [8, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0] := finite_root [key5] (by decide +kernel) (by decide +kernel)
theorem c13 : Root atlas [8, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c14 : Root atlas [8, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c15 : Root atlas [8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c16 : Root atlas [8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c17 : Root atlas [9, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c18 : Root atlas [9, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c19 : Root atlas [9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c20 : Root atlas [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c21 : Root atlas [10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c22 : Root atlas [11, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem c23 : Root atlas [12, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0] := finite_root [] (by decide +kernel) (by decide +kernel)
theorem covers : ∀ ds ∈ coreDegrees 8, Root atlas ds := by
  have eq : coreDegrees 8 = [[4, 4, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0], [4, 4, 4, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0], [6, 4, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [6, 6, 2, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [6, 6, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0], [7, 6, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0], [7, 6, 2, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 7, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [7, 7, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0], [8, 6, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 6, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 7, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [8, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0], [9, 6, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [9, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [10, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0], [10, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [11, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0], [12, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0]] := by decide +kernel
  rw [eq]
  apply mem_every
  exact ⟨c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13,c14,c15,c16,c17,c18,c19,c20,c21,c22,c23,True.intro⟩
end EFLM31Three.Cores08
