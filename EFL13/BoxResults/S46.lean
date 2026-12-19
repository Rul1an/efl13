module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S45
public import EFL13.FreeBoxes.S46E7B002
public import EFL13.FreeBoxes.S46E25B002
public import EFL13.FreeBoxes.S46E42B003
public import EFL13.FreeBoxes.S46E76B002
public import EFL13.FreeBoxes.S46E146B003
public import EFL13.FreeBoxes.S46E224B002
@[expose] public section
namespace EFLBoxResults.S46
open EFLOuter8 EFLOuter8Keys
def n46 : Nat × List Nat := (46,[7, 25, 42, 76, 146, 224, 33, 65, 129, 66, 20, 36, 132, 136, 48, 80])
theorem closed : KeyOK n46 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n46.2 = [7, 25, 42, 76, 146, 224] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S46E7.all
  · exact EFLBoxRuns.S46E25.all
  · exact EFLBoxRuns.S46E42.all
  · exact EFLBoxRuns.S46E76.all
  · exact EFLBoxRuns.S46E146.all
  · exact EFLBoxRuns.S46E224.all
def remaining := EFLBoxResults.S45.remaining.erase n46
theorem count : remaining.length = 5 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S45.complete
  intro n hn
  by_cases eq : n=n46
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S46
