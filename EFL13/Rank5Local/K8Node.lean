module
public import EFL13.Rank5Local.K8Second
@[expose] public section

namespace EFLK8Node
open EFLK8Transport EFLK8Rows EFLK8Second EFLK8Packing

/-- All legal continuations of a prefix are colourable, in the original coordinates. -/
def Done (pre : List Nat) : Prop :=
  ∀ tail, Admissible (pre ++ tail) → EFL13Completion.Colorable (family (pre ++ tail))

def good (pre : List Nat) (cs : List Nat) (e : Entry) : Bool :=
  decide (Function.Injective (vertexAt e.2.2)) && move e.2.2 pre == pre &&
  moveWord e.2.2 e.1 == e.2.1 && cs.contains e.2.1

theorem node (len : pre.length < 4) (rows : List Entry) (cs : List Nat)
    (test : rows.all (good pre cs) = true)
    (cover : ∀ w tail, Admissible (pre ++ w :: tail) → w ∈ rows.map Prod.fst)
    (kids : ∀ c ∈ cs, Done (pre ++ [c])) : Done pre := by
  intro tail ok
  cases tail with
  | nil => have l := ok.length; simp at l; omega
  | cons w tail =>
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp (cover w tail ok)
    have hh := List.all_eq_true.mp test _ he
    simp only [good,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.contains_iff_mem] at hh
    obtain ⟨⟨⟨inj,fix⟩,image⟩,mem⟩ := hh
    have eq : move e.2.2 (pre ++ e.1 :: tail) = (pre ++ [e.2.1]) ++ move e.2.2 tail := by
      simpa only [move,List.map_append,List.map_cons,List.append_assoc,List.singleton_append]
        using congrArg₂ (fun (u v : List Nat) => u ++ v) fix (congrArg (· :: move e.2.2 tail) image)
    apply colour_of_move e.2.2 inj ok
    have moved := admissible_move e.2.2 inj ok
    rw [eq] at moved ⊢
    exact kids _ mem _ moved

theorem leaf (len : pre.length = 4) (color : EFL13Completion.Colorable (family pre)) : Done pre := by
  intro tail ok
  have n := ok.length
  rw [List.length_append,len] at n
  have e : tail.length = 0 := by omega
  simpa [List.length_eq_zero_iff.mp e] using color

end EFLK8Node
