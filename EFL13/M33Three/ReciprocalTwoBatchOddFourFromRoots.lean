module
public import EFL13.M33Three.ReciprocalTwoBatchOddFourPalette
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFour
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem inputOfRoots
    (h0 : ∃ K : Slim.Kit [7, 200, 336, 416], CellsOK K ∧ K.Checked)
    (h1 : ∃ K : Slim.Kit [38, 224, 328, 400], CellsOK K ∧ K.Checked)
    (h2 : ∃ K : Slim.Kit [67, 140, 304, 448], CellsOK K ∧ K.Checked)
    (h3 : ∃ K : Slim.Kit [76, 131, 352, 400], CellsOK K ∧ K.Checked)
    (h4 : ∃ K : Slim.Kit [88, 168, 352, 400], CellsOK K ∧ K.Checked)
    (h5 : ∃ K : Slim.Kit [98, 168, 336, 388], CellsOK K ∧ K.Checked)
    (h6 : ∃ K : Slim.Kit [131, 304, 328, 388], CellsOK K ∧ K.Checked)
    (h7 : ∃ K : Slim.Kit [176, 196, 296, 336], CellsOK K ∧ K.Checked)
    (h8 : ∃ K : Slim.Kit [194, 268, 336, 416], CellsOK K ∧ K.Checked)
    (h9 : ∃ K : Slim.Kit [224, 292, 328, 400], CellsOK K ∧ K.Checked)
    (h10 : ∃ K : Slim.Kit [259, 268, 352, 400], CellsOK K ∧ K.Checked) : Input := by
  intro t ht
  simp only [lev4,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8
  · exact h9
  · exact h10
end EFL13M33Three.QuadNine.OddFour
