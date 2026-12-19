module
public import EFL13.ShortEightCases.PackedCompleteEight
@[expose] public section
namespace EFLShortEight
open Finset

instance (m : PackedMove) : Decidable (MoveSound m) := by
  unfold MoveSound
  infer_instance

def checkMove (m : PackedMove) : Bool := decide (MoveSound m)

def checkRow (table : Array (List PackedMove)) (i : Fin 28) : Bool :=
  let row := table[i.val]!
  decide (row.map (fun m => labelSet m.labels) = indexedBlocks (edgeOf i)) &&
    row.all checkMove

theorem checkRow_sound {table : Array (List PackedMove)}
    (h : ∀ i : Fin 28, checkRow table i = true) : TableComplete table := by
  intro i B b
  obtain ⟨eq,ok⟩ := Bool.and_eq_true_iff.mp (h i)
  have e : (table[i.val]!).map (fun m => labelSet m.labels) =
      indexedBlocks (edgeOf i) := of_decide_eq_true eq
  obtain ⟨m,hm,em⟩ := List.mem_map.mp (e.symm ▸ b)
  exact ⟨m,hm,em,of_decide_eq_true (List.all_eq_true.mp ok m hm)⟩

end EFLShortEight
