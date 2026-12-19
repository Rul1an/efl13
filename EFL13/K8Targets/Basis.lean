module
public import EFL13.Rank5Local.K8ColourFast
@[expose] public section
namespace EFLK8Targets
set_option maxHeartbeats 12000000
set_option maxRecDepth 16000
def valid (rows : List (List Nat × Nat)) :=
  rows.all (fun e => EFLK8ColourFast.accepts e.1 e.2)
theorem applyTable {rows : List (List Nat × Nat)} (test : valid rows = true)
    (ms : List Nat) (h : ms ∈ rows.map Prod.fst) : EFL13Completion.Colorable (EFLK8Packing.family ms) := by
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp h
  exact EFLK8ColourFast.colorable _ _ (List.all_eq_true.mp test _ he)
end EFLK8Targets
