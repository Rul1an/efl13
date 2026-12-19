module
public import Std
@[expose] public section
namespace EFL13M33Stars

/-- Edges are two-point masks. The recurrence only extends disjoint matchings. -/
def enumerate : List Nat → List (List Nat)
  | [] => [[]]
  | e :: tail =>
    let ms := enumerate tail
    ms ++ (ms.filter (fun m => m.all (fun f => e &&& f == 0))).map (e :: ·)

/-- Every disjoint selection is included, in the order of the input edges. -/
theorem covers {m es : List Nat} (sub : m.Sublist es)
    (disj : m.Pairwise (fun a b => a &&& b = 0)) : m ∈ enumerate es := by
  induction sub with
  | slnil => simp [enumerate]
  | cons e _ ih => exact List.mem_append_left _ (ih disj)
  | cons_cons e _ ih =>
    obtain ⟨hd,ht⟩ := List.pairwise_cons.mp disj
    apply List.mem_append_right
    apply List.mem_map.mpr
    exact ⟨_,List.mem_filter.mpr ⟨ih ht,List.all_eq_true.mpr (fun f hf => beq_iff_eq.mpr (hd f hf))⟩,rfl⟩

/-- Filtering the complete edge list therefore gives an enumerated representative. -/
theorem covers_filter (edges : List Nat) (chosen : Nat → Bool)
    (disj : (edges.filter chosen).Pairwise (fun a b => a &&& b = 0)) :
    edges.filter chosen ∈ enumerate edges :=
  covers List.filter_sublist disj

end EFL13M33Stars
