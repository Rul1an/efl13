module
public import EFL13.M33Three.QuadNineColdChart
public import EFL13.M33Three.QuadNineColdBlock00
public import EFL13.M33Three.QuadNineColdBlock03
public import EFL13.M33Three.QuadNineColdBlock06
public import EFL13.M33Three.QuadNineColdBlock09
public import EFL13.M33Three.QuadNineColdBlock12
public import EFL13.M33Three.QuadNineColdBlock15
public import EFL13.M33Three.QuadNineColdBlock18
public import EFL13.M33Three.QuadNineColdBlock21
public import EFL13.M33Three.QuadNineColdBlock24
public import EFL13.M33Three.QuadNineColdBlock27
@[expose] public section
namespace EFL13M33Three.QuadNine.Stripe3.Two
set_option maxHeartbeats 9600000
set_option maxRecDepth 16384
theorem paintedRows : ∀ q ∈ lastRows, grid smaller q = true := by
  intro q h
  rw [shortOK]
  simp only [lastRows,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cell0
  · exact cell1
  · exact cell2
  · exact cell3
  · exact cell4
  · exact cell5
  · exact cell6
  · exact cell7
  · exact cell8
  · exact cell9
  · exact cell10
  · exact cell11
  · exact cell12
  · exact cell13
  · exact cell14
  · exact cell15
  · exact cell16
  · exact cell17
  · exact cell18
  · exact cell19
  · exact cell20
  · exact cell21
  · exact cell22
  · exact cell23
  · exact cell24
  · exact cell25
  · exact cell26
  · exact cell27
  · exact cell28
  · exact cell29
end EFL13M33Three.QuadNine.Stripe3.Two
