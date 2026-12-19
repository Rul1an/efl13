module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S39
public import EFL13.FreeBoxes.S40E7B000
public import EFL13.FreeBoxes.S40E25B000
public import EFL13.FreeBoxes.S40E42B000
public import EFL13.FreeBoxes.S40E52B000
public import EFL13.FreeBoxes.S40E76B000
public import EFL13.FreeBoxes.S40E146B000
public import EFL13.FreeBoxes.S40E193B000
@[expose] public section
namespace EFLBoxResults.S40
open EFLOuter8 EFLOuter8Keys
def n40 : Nat × List Nat := (40,[7, 25, 42, 52, 76, 146, 193, 33, 66, 132, 136, 80, 96, 160])
theorem closed : KeyOK n40 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n40.2 = [7, 25, 42, 52, 76, 146, 193] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S40E7.all
  · exact EFLBoxRuns.S40E25.all
  · exact EFLBoxRuns.S40E42.all
  · exact EFLBoxRuns.S40E52.all
  · exact EFLBoxRuns.S40E76.all
  · exact EFLBoxRuns.S40E146.all
  · exact EFLBoxRuns.S40E193.all
def remaining := EFLBoxResults.S39.remaining.erase n40
theorem count : remaining.length = 12 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S39.complete
  intro n hn
  by_cases eq : n=n40
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S40
