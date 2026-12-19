module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S20
public import EFL13.FreeBoxes.S42E7B001
public import EFL13.FreeBoxes.S42E25B001
public import EFL13.FreeBoxes.S42E42B002
public import EFL13.FreeBoxes.S42E52B002
public import EFL13.FreeBoxes.S42E76B002
public import EFL13.FreeBoxes.S42E82B002
@[expose] public section
namespace EFLBoxResults.S42
open EFLOuter8 EFLOuter8Keys
def n42 : Nat × List Nat := (42,[7, 25, 42, 52, 76, 82, 33, 65, 129, 130, 132, 136, 144, 96, 160, 192])
theorem closed : KeyOK n42 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n42.2 = [7, 25, 42, 52, 76, 82] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S42E7.all
  · exact EFLBoxRuns.S42E25.all
  · exact EFLBoxRuns.S42E42.all
  · exact EFLBoxRuns.S42E52.all
  · exact EFLBoxRuns.S42E76.all
  · exact EFLBoxRuns.S42E82.all
def remaining := EFLBoxResults.S20.remaining.erase n42
theorem count : remaining.length = 8 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S20.complete
  intro n hn
  by_cases eq : n=n42
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S42
