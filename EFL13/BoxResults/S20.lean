module
public import EFL13.Outer8.BoxGraph
public import EFL13.BoxResults.S19
public import EFL13.OuterBoxes.S20B034
@[expose] public section
namespace EFLBoxResults.S20
open EFLOuter8 EFLOuter8Keys
def n20 : Nat × List Nat := (20,[7, 25, 42, 116, 193, 33, 18, 66, 130, 12, 132, 72, 136, 144, 160])
theorem closed : KeyOK n20 := by
  exact one_quad_box (by decide +kernel) (q := 116) (by decide +kernel) (by decide +kernel) EFLOuterBoxes.S20.all
def remaining := EFLBoxResults.S19.remaining.erase n20
theorem count : remaining.length = 9 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLBoxResults.S19.complete
  intro n hn
  by_cases eq : n=n20
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S20
