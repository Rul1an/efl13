module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S46
public import EFL13.FreeBoxes.S47E7B001
public import EFL13.FreeBoxes.S47E25B002
public import EFL13.FreeBoxes.S47E42B002
public import EFL13.FreeBoxes.S47E84B002
public import EFL13.FreeBoxes.S47E164B002
public import EFL13.FreeBoxes.S47E200B002
@[expose] public section
namespace EFLBoxResults.S47
open EFLOuter8 EFLOuter8Keys
def n47 : Nat × List Nat := (47,[7, 25, 42, 84, 164, 200, 33, 65, 129, 18, 66, 130, 12, 48, 144, 96])
theorem closed : KeyOK n47 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n47.2 = [7, 25, 42, 84, 164, 200] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S47E7.all
  · exact EFLBoxRuns.S47E25.all
  · exact EFLBoxRuns.S47E42.all
  · exact EFLBoxRuns.S47E84.all
  · exact EFLBoxRuns.S47E164.all
  · exact EFLBoxRuns.S47E200.all
def remaining := EFLBoxResults.S46.remaining.erase n47
theorem count : remaining.length = 4 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S46.complete
  intro n hn
  by_cases eq : n=n47
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S47
