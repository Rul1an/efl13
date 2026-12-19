module
public import EFL13.Rank5Local.RestColours
@[expose] public section
namespace EFLM30Two
open EFLRestColours EFLK8ColourScan EFL13Completion
def rowsOK (rows : List (List Nat × Nat)) :=
  rows.all (fun r => scan (r.1.zip (colours r.1 r.2)) 0)
def painted (rows : List (List Nat × Nat)) := ∀ r ∈ rows, Colorable (rawFamily r.1)
theorem painted_of (rows : List (List Nat × Nat)) (check : rowsOK rows = true) : painted rows := by
  intro r hr
  exact rawSound _ _ (length_colours ..) (ok_of_scan _ (List.all_eq_true.mp check _ hr))
end EFLM30Two
