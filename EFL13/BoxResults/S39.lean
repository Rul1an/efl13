module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S38
public import EFL13.FreeBoxes.S39E7B000
public import EFL13.FreeBoxes.S39E25B000
public import EFL13.FreeBoxes.S39E42B000
public import EFL13.FreeBoxes.S39E52B000
public import EFL13.FreeBoxes.S39E76B000
public import EFL13.FreeBoxes.S39E82B000
public import EFL13.FreeBoxes.S39E161B000
@[expose] public section
namespace EFLBoxResults.S39
open EFLOuter8 EFLOuter8Keys
def n39 : Nat × List Nat := (39,[7, 25, 42, 52, 76, 82, 161, 65, 130, 132, 136, 144, 96, 192])
theorem closed : KeyOK n39 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n39.2 = [7, 25, 42, 52, 76, 82, 161] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S39E7.all
  · exact EFLBoxRuns.S39E25.all
  · exact EFLBoxRuns.S39E42.all
  · exact EFLBoxRuns.S39E52.all
  · exact EFLBoxRuns.S39E76.all
  · exact EFLBoxRuns.S39E82.all
  · exact EFLBoxRuns.S39E161.all
def remaining := EFLBoxResults.S38.remaining.erase n39
theorem count : remaining.length = 13 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S38.complete
  intro n hn
  by_cases eq : n=n39
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S39
