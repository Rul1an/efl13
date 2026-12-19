module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S40
public import EFL13.FreeBoxes.S41E7B000
public import EFL13.FreeBoxes.S41E25B000
public import EFL13.FreeBoxes.S41E42B000
public import EFL13.FreeBoxes.S41E76B000
public import EFL13.FreeBoxes.S41E112B000
public import EFL13.FreeBoxes.S41E146B000
public import EFL13.FreeBoxes.S41E164B000
@[expose] public section
namespace EFLBoxResults.S41
open EFLOuter8 EFLOuter8Keys
def n41 : Nat × List Nat := (41,[7, 25, 42, 76, 112, 146, 164, 33, 65, 129, 66, 20, 136, 192])
theorem closed : KeyOK n41 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n41.2 = [7, 25, 42, 76, 112, 146, 164] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S41E7.all
  · exact EFLBoxRuns.S41E25.all
  · exact EFLBoxRuns.S41E42.all
  · exact EFLBoxRuns.S41E76.all
  · exact EFLBoxRuns.S41E112.all
  · exact EFLBoxRuns.S41E146.all
  · exact EFLBoxRuns.S41E164.all
def remaining := EFLBoxResults.S40.remaining.erase n41
theorem count : remaining.length = 11 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S40.complete
  intro n hn
  by_cases eq : n=n41
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S41
