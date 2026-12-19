module
public import EFL13.HighResults.S24
public import EFL13.HighBoxes.S27E0B042
@[expose] public section
namespace EFLHighResults.S27
open EFLOuter8 EFLOuter8Keys
def shape : Nat × List Nat := (27,[7, 25, 98, 172, 33, 65, 129, 10, 18, 130, 20, 68, 72, 48, 80, 144, 192])
theorem closed : CanonicalOK shape := by
  exact all_fixed_box (by decide +kernel) (q := 172) (by decide +kernel) (by decide +kernel) EFLHighBoxRuns.S27E0.all
def remaining := EFLHighResults.S24.remaining.erase shape
theorem count : remaining.length = 26 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, CanonicalOK n) : ∀ n ∈ highSpaces, CanonicalOK n := by
  apply EFLHighResults.S24.complete
  intro n hn
  by_cases eq : n = shape
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLHighResults.S27
