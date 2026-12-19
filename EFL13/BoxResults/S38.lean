module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S17
public import EFL13.FreeBoxes.S38E7B000
public import EFL13.FreeBoxes.S38E25B000
public import EFL13.FreeBoxes.S38E42B000
public import EFL13.FreeBoxes.S38E52B000
public import EFL13.FreeBoxes.S38E76B000
public import EFL13.FreeBoxes.S38E82B000
public import EFL13.FreeBoxes.S38E97B000
@[expose] public section
namespace EFLBoxResults.S38
open EFLOuter8 EFLOuter8Keys
def n38 : Nat × List Nat := (38,[7, 25, 42, 52, 76, 82, 97, 129, 130, 132, 136, 144, 160, 192])
theorem closed : KeyOK n38 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n38.2 = [7, 25, 42, 52, 76, 82, 97] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S38E7.all
  · exact EFLBoxRuns.S38E25.all
  · exact EFLBoxRuns.S38E42.all
  · exact EFLBoxRuns.S38E52.all
  · exact EFLBoxRuns.S38E76.all
  · exact EFLBoxRuns.S38E82.all
  · exact EFLBoxRuns.S38E97.all
def remaining := EFLBoxResults.S17.remaining.erase n38
theorem count : remaining.length = 14 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S17.complete
  intro n hn
  by_cases eq : n=n38
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S38
