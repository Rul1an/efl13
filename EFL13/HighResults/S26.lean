module
public import EFL13.HighResults.S43
public import EFL13.HighBoxes.S26E0B023
@[expose] public section
namespace EFLHighResults.S26
open EFLOuter8 EFLOuter8Keys
def shape : Nat × List Nat := (26,[7, 25, 97, 170, 129, 18, 66, 12, 20, 36, 68, 132, 72, 48, 80, 144, 192])
theorem closed : CanonicalOK shape := by
  exact all_fixed_box (by decide +kernel) (q := 170) (by decide +kernel) (by decide +kernel) EFLHighBoxRuns.S26E0.all
def remaining := EFLHighResults.S43.remaining.erase shape
theorem count : remaining.length = 28 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, CanonicalOK n) : ∀ n ∈ highSpaces, CanonicalOK n := by
  apply EFLHighResults.S43.complete
  intro n hn
  by_cases eq : n = shape
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLHighResults.S26
