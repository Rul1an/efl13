module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S16
public import EFL13.OuterBoxes.S17B023
@[expose] public section
namespace EFLBoxResults.S17
open EFLOuter8 EFLOuter8Keys
def n17 : Nat × List Nat := (17,[7, 25, 42, 76, 180, 33, 65, 129, 18, 66, 130, 136, 80, 96, 192])
theorem closed : KeyOK n17 := by
  exact one_quad_box (by decide +kernel) (q := 180) (by decide +kernel) (by decide +kernel) EFLOuterBoxes.S17.all
def remaining := EFLBoxResults.S16.remaining.erase n17
theorem count : remaining.length = 15 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S16.complete
  intro n hn
  by_cases eq : n=n17
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S17
