module
public import EFL13.SixQuad.NFKernel
public import EFL13.SixQuad.FastCompat
@[expose] public section

namespace EFLLeeg15.FastNF

theorem leaf_eq (k a b : Nat) (cs : List Nat) :
    NFKernel.leaf k a b cs =
      ((cs.sublistsLen 1).map (fun l => a :: b :: l)).filter (tripleMask k) := by
  rw [List.sublistsLen_one]
  simp only [NFKernel.leaf, List.map_map, List.filter_map, Function.comp_def, tripleMask]
  change (if pairMask k a b then
    (cs.reverse.filter (fun c => pairMask k a c && pairMask k b c)).map (fun c => [a,b,c])
    else []) =
    (cs.reverse.filter (fun c => pairMask k a b && pairMask k a c && pairMask k b c)).map
      (fun c => [a,b,c])
  by_cases h : pairMask k a b = true
  · simp [h]
  · have hn := Bool.eq_false_iff.mpr h
    simp [hn]

theorem layer_eq (k a : Nat) (cs : List Nat) :
    NFKernel.layer k a cs = ((cs.sublistsLen 2).map (List.cons a)).filter (tripleMask k) := by
  induction cs with
  | nil => rfl
  | cons b cs ih =>
    rw [NFKernel.layer, ih, leaf_eq, List.sublistsLen_succ_cons,
        List.map_append, List.filter_append, List.map_map]
    rfl

theorem rows_eq (k : Nat) (cs : List Nat) :
    NFKernel.rows k (NFKernel.layers cs) = (cs.sublistsLen 3).filter (tripleMask k) := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    rw [NFKernel.layers, NFKernel.rows_append, ih, List.sublistsLen_succ_cons, List.filter_append]
    simp only [NFKernel.rows, List.flatMap_cons, List.flatMap_nil, List.append_nil, layer_eq]

theorem paired_eq {α β : Type} (p : α → β → Bool) (xs : List α) (ys : List β) :
    NFKernel.paired p xs ys = allPairs p xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys => simp only [NFKernel.paired, allPairs, ih]

theorem checks_eq : NFKernel.check reps = check := rfl

theorem certified (k : Nat) (bs cs : List Nat) (w : List NFKernel.Witness)
    (h : NFKernel.paired (NFKernel.check reps bs)
      (NFKernel.rows k (NFKernel.layers cs)) w = true) :
    allPairs (witOK bs) (((cs.map ofMask).sublistsLen 3).filter (compat k)) w = true := by
  rw [rows_eq, paired_eq, checks_eq] at h
  exact batch_sound k bs cs w h

end EFLLeeg15.FastNF
