module
public import EFL13.M33Three.ReciprocalTwoBatchOddFivePalette
@[expose] public section

namespace EFL13M33Three.QuadNine.OddFive
open Finset LL NineRows Mono39 Walk8 OddThree.OrbitRows
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192

theorem inputOfRoots
    (h0 : ∃ K : Slim.Kit [7, 88, 168, 352, 400], Cells.CellsOK K ∧ K.Checked)
    (h1 : ∃ K : Slim.Kit [11, 56, 196, 336, 416], Cells.CellsOK K ∧ K.Checked)
    (h2 : ∃ K : Slim.Kit [14, 176, 196, 296, 336], Cells.CellsOK K ∧ K.Checked)
    (h3 : ∃ K : Slim.Kit [25, 112, 162, 324, 392], Cells.CellsOK K ∧ K.Checked)
    (h4 : ∃ K : Slim.Kit [28, 224, 304, 321, 386], Cells.CellsOK K ∧ K.Checked)
    (h5 : ∃ K : Slim.Kit [49, 76, 138, 352, 400], Cells.CellsOK K ∧ K.Checked)
    (h6 : ∃ K : Slim.Kit [56, 196, 266, 336, 416], Cells.CellsOK K ∧ K.Checked)
    (h7 : ∃ K : Slim.Kit [56, 196, 268, 336, 416], Cells.CellsOK K ∧ K.Checked)
    (h8 : ∃ K : Slim.Kit [84, 168, 304, 321, 386], Cells.CellsOK K ∧ K.Checked)
    (h9 : ∃ K : Slim.Kit [100, 152, 259, 336, 416], Cells.CellsOK K ∧ K.Checked)
    (h10 : ∃ K : Slim.Kit [131, 224, 296, 336, 388], Cells.CellsOK K ∧ K.Checked)
    (h11 : ∃ K : Slim.Kit [148, 224, 296, 336, 386], Cells.CellsOK K ∧ K.Checked)
    (h12 : ∃ K : Slim.Kit [152, 224, 296, 336, 388], Cells.CellsOK K ∧ K.Checked)
    (h13 : ∃ K : Slim.Kit [162, 196, 296, 336, 385], Cells.CellsOK K ∧ K.Checked)
    (h14 : ∃ K : Slim.Kit [176, 200, 259, 292, 336], Cells.CellsOK K ∧ K.Checked)
    (h15 : ∃ K : Slim.Kit [176, 200, 262, 296, 336], Cells.CellsOK K ∧ K.Checked)
    (h16 : ∃ K : Slim.Kit [176, 200, 274, 292, 321], Cells.CellsOK K ∧ K.Checked)
    (h17 : ∃ K : Slim.Kit [176, 200, 280, 292, 322], Cells.CellsOK K ∧ K.Checked)
    (h18 : ∃ K : Slim.Kit [224, 259, 292, 328, 400], Cells.CellsOK K ∧ K.Checked) : Input := by
  intro t ht
  simp only [lev5,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · exact h11
  · exact h12
  · exact h13
  · exact h14
  · exact h15
  · exact h16
  · exact h17
  · exact h18
end EFL13M33Three.QuadNine.OddFive
