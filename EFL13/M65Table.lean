module
public import EFL13.M65Chunk0
public import EFL13.M65Chunk1
public import EFL13.M65Chunk2
public import EFL13.M65Chunk3
public import EFL13.M65Chunk4
public import EFL13.M65Chunk5
public import EFL13.M65Chunk6
public import EFL13.M65Chunk7
public import EFL13.M65Chunk8
public import EFL13.M65Chunk9
public import EFL13.M65Chunk10
public import EFL13.M65Chunk11
@[expose] public section

namespace EFL65
open EFL68

set_option maxHeartbeats 0
set_option maxRecDepth 32000

private def choices : List Choice :=
  M65Chunk0.choices ++
  M65Chunk1.choices ++
  M65Chunk2.choices ++
  M65Chunk3.choices ++
  M65Chunk4.choices ++
  M65Chunk5.choices ++
  M65Chunk6.choices ++
  M65Chunk7.choices ++
  M65Chunk8.choices ++
  M65Chunk9.choices ++
  M65Chunk10.choices ++
  M65Chunk11.choices

private def checkedRows : List (List Mask) :=
  M65Chunk0.rows ++
  M65Chunk1.rows ++
  M65Chunk2.rows ++
  M65Chunk3.rows ++
  M65Chunk4.rows ++
  M65Chunk5.rows ++
  M65Chunk6.rows ++
  M65Chunk7.rows ++
  M65Chunk8.rows ++
  M65Chunk9.rows ++
  M65Chunk10.rows ++
  M65Chunk11.rows

private theorem all_rows : checkedRows = patterns := by
  decide +kernel

private theorem exact_coverage : choices.map observedChoice = patterns := by
  rw [← all_rows]
  simp only [choices, checkedRows, List.map_append,
    M65Chunk0.checked,
    M65Chunk1.checked,
    M65Chunk2.checked,
    M65Chunk3.checked,
    M65Chunk4.checked,
    M65Chunk5.checked,
    M65Chunk6.checked,
    M65Chunk7.checked,
    M65Chunk8.checked,
    M65Chunk9.checked,
    M65Chunk10.checked,
    M65Chunk11.checked]

theorem model_of_pattern (row : List Mask) (mem : row ∈ patterns) :
    ∃ m : Model, m.Good ∧ observedFast m.lines = row := by
  rw [← exact_coverage] at mem
  obtain ⟨r,_,e⟩ := List.mem_map.mp mem
  exact ⟨choose r,choose_good r,e⟩

end EFL65
