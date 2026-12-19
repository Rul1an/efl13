module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S44
public import EFL13.FreeBoxes.S45E7B002
public import EFL13.FreeBoxes.S45E25B002
public import EFL13.FreeBoxes.S45E42B003
public import EFL13.FreeBoxes.S45E76B002
public import EFL13.FreeBoxes.S45E112B002
public import EFL13.FreeBoxes.S45E146B003
@[expose] public section
namespace EFLBoxResults.S45
open EFLOuter8 EFLOuter8Keys
def n45 : Nat × List Nat := (45,[7, 25, 42, 76, 112, 146, 33, 65, 129, 66, 20, 36, 132, 136, 160, 192])
theorem closed : KeyOK n45 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n45.2 = [7, 25, 42, 76, 112, 146] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S45E7.all
  · exact EFLBoxRuns.S45E25.all
  · exact EFLBoxRuns.S45E42.all
  · exact EFLBoxRuns.S45E76.all
  · exact EFLBoxRuns.S45E112.all
  · exact EFLBoxRuns.S45E146.all
def remaining := EFLBoxResults.S44.remaining.erase n45
theorem count : remaining.length = 6 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S44.complete
  intro n hn
  by_cases eq : n=n45
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S45
