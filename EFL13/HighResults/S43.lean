module
public import EFL13.Outer8.HighSplit
public import EFL13.HighBoxes.S43E7B002
public import EFL13.HighBoxes.S43E25B002
public import EFL13.HighBoxes.S43E42B003
public import EFL13.HighBoxes.S43E52B003
public import EFL13.HighBoxes.S43E76B002
public import EFL13.HighBoxes.S43E146B002
@[expose] public section
namespace EFLHighResults.S43
open EFLOuter8 EFLOuter8Keys
def shape : Nat × List Nat := (43,[7, 25, 42, 52, 76, 146, 33, 65, 129, 66, 132, 136, 80, 96, 160, 192])
theorem closed : CanonicalOK shape := by
  apply all_free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have eq : options shape.2 = [7, 25, 42, 52, 76, 146] := by decide +kernel
  rw [eq] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLHighBoxRuns.S43E7.all
  · exact EFLHighBoxRuns.S43E25.all
  · exact EFLHighBoxRuns.S43E42.all
  · exact EFLHighBoxRuns.S43E52.all
  · exact EFLHighBoxRuns.S43E76.all
  · exact EFLHighBoxRuns.S43E146.all
def remaining := highSpaces.erase shape
theorem count : remaining.length = 29 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, CanonicalOK n) : ∀ n ∈ highSpaces, CanonicalOK n := by
  intro n hn
  by_cases eq : n = shape
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLHighResults.S43
