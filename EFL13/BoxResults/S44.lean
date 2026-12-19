module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S42
public import EFL13.FreeBoxes.S44E7B002
public import EFL13.FreeBoxes.S44E25B003
public import EFL13.FreeBoxes.S44E42B002
public import EFL13.FreeBoxes.S44E52B003
public import EFL13.FreeBoxes.S44E76B003
public import EFL13.FreeBoxes.S44E193B002
@[expose] public section
namespace EFLBoxResults.S44
open EFLOuter8 EFLOuter8Keys
def n44 : Nat × List Nat := (44,[7, 25, 42, 52, 76, 193, 33, 18, 66, 130, 132, 136, 80, 144, 96, 160])
theorem closed : KeyOK n44 := by
  apply free_box (by decide +kernel) ⟨7,by decide +kernel⟩
  intro e he
  have exactList : options n44.2 = [7, 25, 42, 52, 76, 193] := by decide +kernel
  rw [exactList] at he
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl
  · exact EFLBoxRuns.S44E7.all
  · exact EFLBoxRuns.S44E25.all
  · exact EFLBoxRuns.S44E42.all
  · exact EFLBoxRuns.S44E52.all
  · exact EFLBoxRuns.S44E76.all
  · exact EFLBoxRuns.S44E193.all
def remaining := EFLBoxResults.S42.remaining.erase n44
theorem count : remaining.length = 7 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S42.complete
  intro n hn
  by_cases eq : n=n44
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S44
