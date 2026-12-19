module
public import EFL13.CycleCore
@[expose] public section

namespace SixCycle
open Finset

set_option maxHeartbeats 0
set_option maxRecDepth 32000

private def seven (a b c d e f g : Vert) : Vert → Vert
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f
  | 6 => g

private def rows : List Model := [
  ⟨true,seven 0 1 2 3 4 6 5⟩,
  ⟨true,seven 0 1 2 3 4 5 6⟩,
  ⟨true,seven 0 1 2 3 5 4 6⟩,
  ⟨true,seven 4 5 6 0 1 3 2⟩,
  ⟨false,seven 0 1 3 5 6 4 2⟩,
  ⟨false,seven 0 1 3 6 5 4 2⟩,
  ⟨false,seven 0 1 3 4 6 5 2⟩,
  ⟨false,seven 0 1 3 6 4 5 2⟩,
  ⟨false,seven 0 1 3 4 5 6 2⟩,
  ⟨false,seven 0 1 3 5 4 6 2⟩,
  ⟨false,seven 0 1 4 6 5 3 2⟩,
  ⟨false,seven 0 1 4 5 6 3 2⟩,
  ⟨true,seven 3 5 6 0 1 4 2⟩,
  ⟨false,seven 0 1 4 3 6 5 2⟩,
  ⟨false,seven 0 1 4 6 3 5 2⟩,
  ⟨false,seven 0 1 4 3 5 6 2⟩,
  ⟨false,seven 0 1 4 5 3 6 2⟩,
  ⟨false,seven 0 1 5 6 4 3 2⟩,
  ⟨false,seven 0 1 5 4 6 3 2⟩,
  ⟨false,seven 0 1 5 6 3 4 2⟩,
  ⟨false,seven 0 1 5 3 6 4 2⟩,
  ⟨true,seven 3 4 6 0 1 5 2⟩,
  ⟨false,seven 0 1 5 3 4 6 2⟩,
  ⟨false,seven 0 1 5 4 3 6 2⟩,
  ⟨false,seven 0 1 6 5 4 3 2⟩,
  ⟨false,seven 0 1 6 4 5 3 2⟩,
  ⟨false,seven 0 1 6 5 3 4 2⟩,
  ⟨false,seven 0 1 6 3 5 4 2⟩,
  ⟨false,seven 0 1 6 4 3 5 2⟩,
  ⟨false,seven 0 1 6 3 4 5 2⟩,
  ⟨true,seven 3 4 5 0 1 6 2⟩,
]

private theorem covered : (rows.map Model.lines).toFinset = accepted := by
  decide +kernel

private theorem good : ∀ m ∈ rows, Function.Injective m.order := by
  decide +kernel

/-- Every two-regular seven-point graph of pairs is C7 or C3+C4 up to relabelling. -/
theorem classify (G : Graph) (reg : Regular G) (pairs : PairOnly G) : IsCycleType G := by
  obtain ⟨e,he⟩ := normalize G reg pairs
  rw [← covered] at he
  obtain ⟨m,hm,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
  have cyc : IsCycleType (relabel e G) := eq ▸ model_type m (good m hm)
  have back := isCycleType_relabel e.symm.injective cyc
  rwa [relabel_inverse e e.symm (X := univ) (fun _ _ => subset_univ _) 
    (fun p _ => e.symm_apply_apply p)] at back

end SixCycle
