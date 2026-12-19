module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S41
public import EFL13.OuterBoxes.S19B024
@[expose] public section
namespace EFLBoxResults.S19
open EFLOuter8 EFLOuter8Keys
def n19 : Nat × List Nat := (19,[7, 25, 42, 84, 225, 18, 66, 130, 12, 36, 132, 72, 136, 48, 144])
theorem closed : KeyOK n19 := by
  exact one_quad_box (by decide +kernel) (q := 225) (by decide +kernel) (by decide +kernel) EFLOuterBoxes.S19.all
def remaining := EFLBoxResults.S41.remaining.erase n19
theorem count : remaining.length = 10 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S41.complete
  intro n hn
  by_cases eq : n=n19
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S19
