module
public import EFL13.Outer8.BoxGraph
public import EFL13.Outer8Keys.Seventeen
public import EFL13.OuterBoxes.S16B021
@[expose] public section
namespace EFLBoxResults.S16
open EFLOuter8 EFLOuter8Keys
def n16 : Nat × List Nat := (16,[7, 25, 42, 52, 204, 33, 65, 129, 18, 66, 130, 80, 144, 96, 160])
theorem closed : KeyOK n16 := by
  exact one_quad_box (by decide +kernel) (q := 204) (by decide +kernel) (by decide +kernel) EFLOuterBoxes.S16.all
def remaining := EFLOuter8Keys.remaining17.erase n16
theorem count : remaining.length = 16 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, KeyOK n) : ∀ n ∈ remaining18, KeyOK n := by
  apply EFLOuter8Keys.with17
  intro n hn
  by_cases eq : n=n16
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLBoxResults.S16
