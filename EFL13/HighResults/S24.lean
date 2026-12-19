module
public import EFL13.HighResults.S26
public import EFL13.HighBoxes.S24E0B032
@[expose] public section
namespace EFLHighResults.S24
open EFLOuter8 EFLOuter8Keys
def shape : Nat × List Nat := (24,[7, 25, 42, 204, 33, 65, 129, 18, 66, 130, 20, 36, 48, 80, 144, 96, 160])
theorem closed : CanonicalOK shape := by
  exact all_fixed_box (by decide +kernel) (q := 204) (by decide +kernel) (by decide +kernel) EFLHighBoxRuns.S24E0.all
def remaining := EFLHighResults.S26.remaining.erase shape
theorem count : remaining.length = 27 ∧ (remaining.map Prod.fst).Nodup := by decide +kernel
theorem complete (h : ∀ n ∈ remaining, CanonicalOK n) : ∀ n ∈ highSpaces, CanonicalOK n := by
  apply EFLHighResults.S26.complete
  intro n hn
  by_cases eq : n = shape
  · exact eq ▸ closed
  · exact h n ((List.mem_erase_of_ne eq).mpr hn)
end EFLHighResults.S24
